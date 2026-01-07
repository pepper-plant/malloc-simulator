/**
 * @file mm.c
 * @brief A 64-bit struct-based implicit free list memory allocator
 *
 * 15-213: Introduction to Computer Systems
 *
 * TODO: insert your documentation here. :)
 *
 *************************************************************************
 *
 * ADVICE FOR STUDENTS.
 * - Step 0: Please read the writeup!
 * - Step 1: Write your heap checker.
 * - Step 2: Write contracts / debugging assert statements.
 * - Good luck, and have fun!
 *
 *************************************************************************
 *
 * @author Anika Bahri <abahri@andrew.cmu.edu>
 */

#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

#include "memlib.h"
#include "mm.h"

/* Do not change the following! */

#ifdef DRIVER
/* create aliases for driver tests */
#define malloc mm_malloc
#define free mm_free
#define realloc mm_realloc
#define calloc mm_calloc
#define memset mem_memset
#define memcpy mem_memcpy
#endif /* def DRIVER */

/* You can change anything from here onward */

/*
 *****************************************************************************
 * If DEBUG is defined (such as when running mdriver-dbg), these macros      *
 * are enabled. You can use them to print debugging output and to check      *
 * contracts only in debug mode.                                             *
 *                                                                           *
 * Only debugging macros with names beginning "dbg_" are allowed.            *
 * You may not define any other macros having arguments.                     *
 *****************************************************************************
 */
#ifdef DEBUG
/* When DEBUG is defined, these form aliases to useful functions */
#define dbg_requires(expr) assert(expr)
#define dbg_assert(expr) assert(expr)
#define dbg_ensures(expr) assert(expr)
#define dbg_printf(...) ((void)printf(__VA_ARGS__))
#define dbg_printheap(...) print_heap(__VA_ARGS__)
#else
/* When DEBUG is not defined, these should emit no code whatsoever,
 * not even from evaluation of argument expressions.  However,
 * argument expressions should still be syntax-checked and should
 * count as uses of any variables involved.  This used to use a
 * straightforward hack involving sizeof(), but that can sometimes
 * provoke warnings about misuse of sizeof().  I _hope_ that this
 * newer, less straightforward hack will be more robust.
 * Hat tip to Stack Overflow poster chqrlie (see
 * https://stackoverflow.com/questions/72647780).
 */
#define dbg_discard_expr_(...) ((void)((0) && printf(__VA_ARGS__)))
#define dbg_requires(expr) dbg_discard_expr_("%d", !(expr))
#define dbg_assert(expr) dbg_discard_expr_("%d", !(expr))
#define dbg_ensures(expr) dbg_discard_expr_("%d", !(expr))
#define dbg_printf(...) dbg_discard_expr_(__VA_ARGS__)
#define dbg_printheap(...) ((void)((0) && print_heap(__VA_ARGS__)))
#endif

/* Basic constants */
#define BUCKET_NUM 10

typedef uint64_t word_t;

/** @brief Word and header size (8 bytes) */
static const size_t wsize = sizeof(word_t);

/** @brief Double word size (16 bytes) */
static const size_t dsize = 2 * wsize;

/** @brief Minimum block size (16 bytes) */
static const size_t min_block_size = dsize;

/** @brief Extend block size (4096 bytes) */
static const size_t chunksize = (1 << 12);

/** @brief Gets rightmost bit from header/footer */
static const word_t alloc_mask = 0x1;

/** @brief Gets block size from leftmost 4 bits of header/footer */
static const word_t size_mask = ~(word_t)0xF;

/** @brief Gets second rightmost bit from header/footer */
static const word_t prev_alloc_mask = 0x2;

/** @brief Gets third rightmost bit from header/footer */
static const word_t mini_block_mask = 0x4;

/** @brief Represents the header and payload of one block in the heap */
typedef struct block {
    /** @brief Header contains size + allocation flag */
    word_t header;
    union {
        struct {
            struct block *next;
            struct block *prev;
        };
        char payload[0];
    };
} block_t;

/* Global variables */

/** @brief Pointer to first block in the heap */
static block_t *heap_start = NULL;

/** @brief Pointer to list of free blocks (previously used for explicit
 * implmentation) */
// static block_t *free_start = NULL; // explicit

/** @brief Buckets that contain free blocks based on range*/
static block_t *free_seg_list[BUCKET_NUM];

/** @brief Pointer to keep track of epilogue (heap's last 8 bytes) */
static word_t epilogue = 0;

/*
 *****************************************************************************
 * The functions below are short wrapper functions to perform                *
 * bit manipulation, pointer arithmetic, and other helper operations.        *
 *                                                                           *
 * We've given you the function header comments for the functions below      *
 * to help you understand how this baseline code works.                      *
 *                                                                           *
 * Note that these function header comments are short since the functions    *
 * they are describing are short as well; you will need to provide           *
 * adequate details for the functions that you write yourself!               *
 *****************************************************************************
 */

/*
 * ---------------------------------------------------------------------------
 *                        BEGIN SHORT HELPER FUNCTIONS
 * ---------------------------------------------------------------------------
 */

/**
 * @brief Returns the maximum of two integers.
 * @param[in] x
 * @param[in] y
 * @return `x` if `x > y`, and `y` otherwise.
 */
static size_t max(size_t x, size_t y) {
    return (x > y) ? x : y;
}

/**
 * @brief Rounds `size` up to next multiple of n
 * @param[in] size
 * @param[in] n
 * @return The size after rounding up
 */
static size_t round_up(size_t size, size_t n) {
    return n * ((size + (n - 1)) / n);
}

/**
 * @brief Packs the `size` and `alloc` of a block into a word suitable for
 *        use as a packed value.
 *
 * Packed values are used for both headers and footers.
 *
 * The allocation status is packed into the lowest bit of the word.
 *
 * @param[in] size The size of the block being represented
 * @param[in] alloc True if the block is allocated
 * @return The packed value
 */

static word_t pack(size_t size, bool is_mini, bool prev_alloc, bool alloc) {
    word_t word = size;
    if (alloc) {
        word |= alloc_mask;
    }
    if (prev_alloc) {
        word |= prev_alloc_mask;
    }
    if (is_mini) {
        word |= mini_block_mask;
    }
    return word;
}

/**
 * @brief Extracts the size represented in a packed word.
 *
 * This function simply clears the lowest 4 bits of the word, as the heap
 * is 16-byte aligned.
 *
 * @param[in] word
 * @return The size of the block represented by the word
 */
static size_t extract_size(word_t word) {
    return (word & size_mask);
}

/**
 * @brief Extracts the size of a block from its header.
 * @param[in] block
 * @return The size of the block
 */
static size_t get_size(block_t *block) {
    return extract_size(block->header);
}

/**
 * @brief Given a payload pointer, returns a pointer to the corresponding
 *        block.
 * @param[in] bp A pointer to a block's payload
 * @return The corresponding block
 */
static block_t *payload_to_header(void *bp) {
    return (block_t *)((char *)bp - offsetof(block_t, payload));
}

/**
 * @brief Given a block pointer, returns a pointer to the corresponding
 *        payload.
 * @param[in] block
 * @return A pointer to the block's payload
 * @pre The block must be a valid block, not a boundary tag.
 */
static void *header_to_payload(block_t *block) {
    dbg_requires(get_size(block) != 0);
    return (void *)(block->payload);
}

/**
 * @brief Given a block pointer, returns a pointer to the corresponding
 *        footer.
 * @param[in] block
 * @return A pointer to the block's footer
 * @pre The block must be a valid block, not a boundary tag.
 */
static word_t *header_to_footer(block_t *block) {
    dbg_requires(get_size(block) != 0 &&
                 "Called header_to_footer on the epilogue block");
    return (word_t *)(block->payload + get_size(block) - dsize);
}

/**
 * @brief Given a block footer, returns a pointer to the corresponding
 *        header.
 * @param[in] footer A pointer to the block's footer
 * @return A pointer to the start of the block
 * @pre The footer must be the footer of a valid block, not a boundary tag.
 */
static block_t *footer_to_header(word_t *footer) {
    size_t size = extract_size(*footer);
    // dbg_assert(size != 0 && "Called footer_to_header on the prologue block");
    if (size == 0)
        return (block_t *)(footer);
    return (block_t *)((char *)footer + wsize - size);
}

/**
 * @brief Returns the payload size of a given block.
 *
 * The payload size is equal to the entire block size minus the sizes of the
 * block's header and footer.
 *
 * @param[in] block
 * @return The size of the block's payload
 */
static size_t get_payload_size(block_t *block) {
    size_t asize = get_size(block);
    return asize - wsize;
}

/**
 * @brief Returns the allocation status of a given header value.
 *
 * This is based on the lowest bit of the header value.
 *
 * @param[in] word
 * @return The allocation status correpsonding to the word
 */
static bool extract_alloc(word_t word) {
    return (bool)(word & alloc_mask);
}

/**
 * @brief Returns the allocation status of a given header value.
 *
 * This is based on the second lowest bit of the header value.
 *
 * @param[in] word
 * @return The allocation status correpsonding to the word
 */
static bool extract_prev_alloc(word_t word) {
    return (bool)(word & prev_alloc_mask);
}

/**
 * @brief Returns the mini block status of a given header value.
 *
 * This is based on the second lowest bit of the header value.
 *
 * @param[in] word
 * @return The allocation status correpsonding to the word
 */
static bool extract_is_mini(word_t word) {
    return (bool)(word & mini_block_mask);
}

/**
 * @brief Returns the allocation status of a block, based on its header.
 * @param[in] block
 * @return The allocation status of the block
 */
static bool get_alloc(block_t *block) {
    return extract_alloc(block->header);
}

/**
 * @brief Returns the allocation status of a block's previous block, based on
 * its header.
 * @param[in] block
 * @return The allocation status of the block's previous block
 */
static bool get_prev_alloc(block_t *block) {
    return extract_prev_alloc(block->header);
}

/**
 * @brief Returns the mini block status of a block, based on its header.
 * @param[in] block
 * @return The mini block status of the block
 */
static bool get_is_mini(block_t *block) {
    return extract_is_mini(block->header);
}

/**
 * @brief Writes an epilogue header at the given address.
 *
 * The epilogue header has size 0, and is marked as allocated.
 *
 * @param[out] block The location to write the epilogue header
 */
static void write_epilogue(block_t *block, bool alloc) {
    dbg_requires(block != NULL);
    dbg_requires((char *)block == (char *)mem_heap_hi() - 7);
    block->header = pack(0, false, alloc, true);
    epilogue = block->header;
}

/**
 * @brief Finds the footer of the previous block on the heap.
 * @param[in] block A block in the heap
 * @return The location of the previous block's footer
 */
static word_t *find_prev_footer(block_t *block) {
    // Compute previous footer position as one word before the header
    return &(block->header) - 1;
}

/**
 * @brief Finds the previous consecutive block on the heap.
 *
 * This is the previous block in the "implicit list" of the heap.
 *
 * If the function is called on the first block in the heap, NULL will be
 * returned, since the first block in the heap has no previous block!
 *
 * The position of the previous block is found by reading the previous
 * block's footer to determine its size, then calculating the start of the
 * previous block based on its size.
 *
 * @param[in] block A block in the heap
 * @return The previous consecutive block in the heap.
 */
static block_t *find_prev(block_t *block) {
    dbg_requires(block != NULL);
    word_t *footerp = find_prev_footer(block);

    // Return NULL if called on first block in the heap
    if (extract_size(*footerp) == 0) {
        dbg_printf("Called find_prev on first block in the heap");
        return NULL;
    }
    return footer_to_header(footerp);
}

/**
 * @brief Finds the next consecutive block on the heap.
 *
 * This function accesses the next block in the "implicit list" of the heap
 * by adding the size of the block.
 *
 * @param[in] block A block in the heap
 * @return The next consecutive block on the heap
 * @pre The block is not the epilogue
 */
static block_t *find_next(block_t *block) {
    dbg_requires(block != NULL);
    dbg_requires(get_size(block) != 0 &&
                 "Called find_next on the last block in the heap");
    return (block_t *)((char *)block + get_size(block));
}

/**
 * @brief Writes a block starting at the given address.
 *
 * This function writes both a header and footer, where the location of the
 * footer is computed in relation to the header.
 *
 * @param[out] block The location to begin writing the block header
 * @param[in] size The size of the new block
 * @param[in] alloc The allocation status of the new block
 */
static void write_block(block_t *block, size_t size, bool is_mini,
                        bool prev_alloc, bool alloc) {
    dbg_printf("writing size %zu\n", size);
    dbg_requires(block != NULL);
    dbg_requires(size >= min_block_size);

    block->header = pack(size, is_mini, prev_alloc, alloc);

    if (!alloc && size != dsize) {
        word_t *footerp = header_to_footer(block);
        *footerp = block->header;
    }
}

/**
 * @brief Writes a block's next block starting at the given address.
 *
 * This function writes both a header and footer, where the location of the
 * footer is computed in relation to the header.
 *
 * @param[out] block The location to begin writing the block header
 * @param[in] size The size of the new block
 * @param[in] alloc The allocation status of the new block
 */
static void write_next_block(block_t *block) {
    dbg_printf("writing to next block\n");
    dbg_requires(block != NULL);
    dbg_requires(find_next(block) != NULL);

    block_t *next_block = find_next(block);
    bool is_mini = false;
    if (get_size(block) == dsize)
        is_mini = true;
    next_block->header = pack(get_size(next_block), is_mini, get_alloc(block),
                              get_alloc(next_block));
    if (!get_alloc(next_block) && get_size(next_block) != dsize) {
        word_t *next_block_footerp = header_to_footer(next_block);
        *next_block_footerp = next_block->header;
    }
}

/*
 * ---------------------------------------------------------------------------
 *                        END SHORT HELPER FUNCTIONS
 * ---------------------------------------------------------------------------
 */

/******** The remaining content below are helper and debug routines ********/

/**
 * @brief Fetches the correct bucket index for a block based on its size.
 *
 * @param [in] size The current blocks size
 * @return The bucket index for the seg list
 * @pre The block size is not less than the min block size
 */
static int get_bucket_index(size_t size) {
    dbg_requires(size >= min_block_size);

    for (int i = BUCKET_NUM - 1; i > 0; i--) {
        if (size >= (1 << (i + 4))) {
            return i;
        }
    }
    return 0;
}

/**
 * @brief Prints entire heap as well as a certain free list bucket for
 * debugging.
 *
 * For each block, this function prints out the allocation and previous
 * allocation status, if it's previous block is a mini block, and its size.
 *
 * @param[in] block The heap start
 */
static void print_heap(void) {
    block_t *block = heap_start;
    for (block = heap_start; block != NULL && get_size(block) != 0;
         block = find_next(block)) {
        printf("alloc: %d, prev_alloc: %d, is_mini: %d, size: %zu || ",
               get_alloc(block), get_prev_alloc(block), get_is_mini(block),
               get_size(block));
    }
    printf(" %d  %d, %d, %d\n\n", get_size(block) == 0, get_alloc(block),
           get_prev_alloc(block), get_is_mini(block));
    for (block = free_seg_list[0]; block != NULL && get_size(block) != 0;
         block = block->next) {
        printf("alloc: %d, prev_alloc: %d, is_mini: %d, size: %zu || ",
               get_alloc(block), get_prev_alloc(block), get_is_mini(block),
               get_size(block));
    }
    dbg_printf("\n");
}

/**
 * @brief Removes the free mini block from the segregated list.
 *
 * The function is a helper function for remove_free_block.
 *
 * @param[in] block The block that needs to be removed from the list
 * @pre The block must not be NULL and at least the minimum block size.
 */
static void remove_mini_block(block_t *block) {
    dbg_printf("removing free mini block\n");
    dbg_requires(block != NULL);
    dbg_requires(free_seg_list[0] != NULL);
    dbg_requires(get_size(block) == dsize);

    block_t *cur_block = free_seg_list[0];
    block_t *prev_block = NULL;

    for (cur_block = free_seg_list[0];
         cur_block != NULL && get_size(cur_block) != 0;
         cur_block = cur_block->next) {
        if (cur_block == block) {
            if (prev_block != NULL) {
                prev_block->next = block->next;
            } else {
                free_seg_list[0] = block->next;
            }
            block->next = NULL;
            return;
        }
        prev_block = cur_block;
    }
}

/**
 * @brief Inserts the free mini block into the segregated list.
 *
 * The function is a helper function for insert_free_block.
 *
 * @param[in] block The block that needs to be removed from the list
 * @pre The block must not be NULL and at least the minimum block size.
 */
static void insert_mini_block(block_t *block) {
    dbg_printf("inserting free mini block\n");
    dbg_printf("%d\n", free_seg_list[0] == NULL);
    dbg_assert(get_size(block) == 16);
    dbg_assert(!get_alloc(block));

    if (free_seg_list[0] == NULL) {
        block->next = NULL;
        free_seg_list[0] = block;
    } else {
        block->next = free_seg_list[0];
        free_seg_list[0] = block;

        dbg_printf("%d\n", find_next(block) == NULL);
    }
}

/**
 * @brief Removes the free block from the segregates list.
 *
 * The function removes free blocks from their designated bucked in the
 * free_seg_list. If the block is a mini block, the next pointers are changed,
 * otherwise both the block's prev and next block's pointers are changed.
 *
 * @param[in] block The block that needs to be removed from the list
 * @pre The block must not be NULL and at least the minimum block size.
 */
static void remove_free_block(block_t *block) {
    dbg_printf("removing free block of size %zu\n", get_size(block));
    dbg_requires(block != NULL);
    dbg_requires(get_size(block) >= min_block_size);

    size_t block_size = get_size(block);

    if (block_size == dsize) {
        remove_mini_block(block);
        return;
    }

    int bucket = get_bucket_index(block_size);

    if (block->prev != NULL) {
        block->prev->next = block->next;
    } else {
        free_seg_list[bucket] = block->next;
    }
    if (block->next != NULL) {
        block->next->prev = block->prev;
    }
    block->prev = NULL;
    block->next = NULL;
}

/**
 * @brief Inserts the free block into the segregated list.
 *
 * The function removes free blocks from their designated bucked in the
 * free_seg_list. If the block is a mini block, the next pointers are changed,
 * otherwise both the block's prev and next block's pointers are changed.
 *
 * @param[in] block The block that needs to be removed from the list
 * @pre The block must not be NULL and at least the minimum block size.
 */
static void insert_free_block(block_t *block) {
    dbg_printf("inserting free block of size %zu\n", get_size(block));
    if (get_size(block) == dsize) {
        insert_mini_block(block);
        return;
    }
    if (free_seg_list[get_bucket_index(get_size(block))] == NULL) {
        free_seg_list[get_bucket_index(get_size(block))] = block;
        block->prev = NULL;
        block->next = NULL;
    } else {
        free_seg_list[get_bucket_index(get_size(block))]->prev = block;
        block->next = free_seg_list[get_bucket_index(get_size(block))];
        block->prev = NULL;
        free_seg_list[get_bucket_index(get_size(block))] = block;
    }
}

/**
 * @brief Joins consecutive free blocks in the heap together.
 *
 * The function looks at if the current free block's next and/or prev blocks
 * are not allocated and removes the blocks, rewrites the the size, and inserts
 * the new free block in free_seg_list.
 *
 * @param[in] block
 * @return The coalesced block
 * @pre The block must not be NULL and must be free.
 */
static block_t *coalesce_block(block_t *block) {
    dbg_printf("coalescing\n");
    dbg_requires(block != NULL);
    dbg_requires(!get_alloc(block));

    block_t *prev_block = NULL;
    block_t *next_block = find_next(block);

    bool prev_free = !get_prev_alloc(block);
    bool next_free = true;

    size_t prev_size = 0;
    size_t curr_size = get_size(block);
    size_t next_size = get_size(next_block);

    bool is_mini = get_is_mini(block); // is prev a mini?

    if (next_block == NULL || next_size == 0 || get_alloc(next_block))
        next_free = false;

    if (prev_free && is_mini) {
        prev_block = (block_t *)((char *)block - dsize);
    } else if (prev_free) {
        prev_block = find_prev(block);
    }

    if (prev_block != NULL)
        prev_size = get_size(prev_block);

    if (!prev_free && next_free) {
        dbg_printf("case 1\n");
        remove_free_block(block);
        dbg_printf("here 1\n");
        remove_free_block(next_block);
        dbg_printf("here 2\n");
        write_block(block, curr_size + next_size, is_mini,
                    get_prev_alloc(block), false);
        insert_free_block(block);
    }
    if (prev_free && !next_free) {
        dbg_printf("case 2\n");
        remove_free_block(block);
        remove_free_block(prev_block);
        write_block(prev_block, curr_size + prev_size, get_is_mini(prev_block),
                    get_prev_alloc(prev_block), false);
        block = prev_block;
        insert_free_block(block);
    }
    if (prev_free && next_free) {
        dbg_printf("case 3\n");
        remove_free_block(next_block);
        remove_free_block(prev_block);
        remove_free_block(block);
        write_block(prev_block, curr_size + next_size + prev_size,
                    get_is_mini(prev_block), get_prev_alloc(prev_block), false);
        block = prev_block;
        insert_free_block(block);
    }

    if (find_next(block) != NULL)
        write_next_block(block);

    dbg_ensures(!get_alloc(block));
    dbg_printf("finished coalescing\n");
    return block;
}

/**
 * @brief Extends the memory heap
 *
 * The funtction adds more free memory to the end of the heap of a requested
 * size and coalesces it with the previous block in the heap if that previous
 * block is free.
 *
 * @param[in] size
 * @return The free block that was added to the heap
 * @pre The size must be at least the minimum block size.
 */
static block_t *extend_heap(size_t size) {
    dbg_printf("extending heap by size %zu\n", size);
    dbg_requires(size >= min_block_size);
    void *bp;
    bool prev_alloc = extract_prev_alloc(epilogue);
    bool is_mini = extract_is_mini(epilogue);

    // Allocate an even number of words to maintain alignment
    size = round_up(size, dsize);
    if ((bp = mem_sbrk((intptr_t)size)) == (void *)-1) {
        return NULL;
    }
    block_t *block = payload_to_header(bp);
    write_block(block, size, is_mini, prev_alloc, false);

    // Create new epilogue header
    block_t *block_next = find_next(block);
    write_epilogue(block_next, false);
    block->next = NULL;
    insert_free_block(block);

    // Coalesce in case the previous block was free
    block = coalesce_block(block);

    dbg_ensures(!get_alloc(block));
    return block;
}

/**
 * @brief Splits the block when allocated space in smaller than free space.
 *
 * The function splits the allocated block into two sizes following alignment
 * conventions with the first block being allocated and the second block being
 * freed.
 *
 * @param[in] block
 * @param[in] asize
 * @pre The block must be allocated, have the proper alignment size and be at
 * least the minimum block size.
 * @post The block must be allocated.
 */
static void split_block(block_t *block, size_t asize) {
    dbg_printf("splitting block, allocating %zu\n", asize);
    dbg_requires(get_alloc(block));
    dbg_requires(asize % wsize == 0);
    dbg_requires(asize >= min_block_size);
    block_t *block_next;

    bool prev_alloc = get_prev_alloc(block);
    bool is_mini = get_is_mini(block);
    size_t block_size = get_size(block);

    remove_free_block(block);

    if ((block_size - asize) >= min_block_size) {
        write_block(block, asize, is_mini, prev_alloc, true);
        block_next = find_next(block);

        is_mini = (get_size(block) == dsize);
        write_block(block_next, block_size - asize, is_mini, true, false);

        is_mini = (get_size(block_next) == dsize);
        insert_free_block(block_next);
        if (find_next(block_next) != NULL)
            write_next_block(block_next);

        if (get_size(find_next(block_next)) == 0)
            epilogue = pack(0, is_mini, false, true);
    }

    dbg_ensures(get_alloc(block));
}

/**
 * @brief Finds a free block for the requested size to be allocated in.
 *
 * The function using a combination of of first fist and best fit to maximize
 * throughput.
 *
 * @param[in] asize
 * @return The free block best fit to allocate.
 * @pre The asize must be atv least the minimum block size.
 */
static block_t *find_fit(size_t asize) {
    dbg_printf("finding fit for size %zu\n", asize);
    dbg_requires(asize >= min_block_size);
    block_t *block;
    block_t *best_fit = NULL;
    int counter = 0;
    int index = get_bucket_index(asize);

    for (int i = index; i < BUCKET_NUM; i++) {
        for (block = free_seg_list[i]; block != NULL && get_size(block) > 0;
             block = block->next) {
            if (!(get_alloc(block)) && (asize <= get_size(block))) {
                counter++;
                if (best_fit == NULL)
                    best_fit = block;
                else {
                    if (get_size(block) < get_size(best_fit))
                        best_fit = block;
                }
            }
            if (counter == 13)
                return best_fit;
        }
    }
    return best_fit;
}

/**
 * @brief Checks consistency in the heap, used for debugging.
 * @param[in] line
 * @return The error, the line number where error occured, and false,
 * otherwise true.
 */
bool mm_checkheap(int line) {
    print_heap();
    block_t *mmp = heap_start;
    int free_block_counter = 0;

    if (get_size((mem_heap_lo())) != 0) {
        printf("bad prologue header from line %d\n", line);
        return false;
    }

    for (mmp = heap_start; get_size(mmp) != 0; mmp = find_next(mmp)) {
        if (get_size(mmp) % wsize != 0) {
            printf("block doesn't fit alignment requirements from line %d\n",
                   line);
            return false;
        }
        if ((size_t)(mmp) + get_size(mmp) > (size_t)(mem_heap_hi())) {
            printf("block size goes beyond heap boundaries from line %d\n",
                   line);
            return false;
        }
        if (get_alloc(mmp) != get_prev_alloc(find_next(mmp))) {
            printf("curr_block's alloc and curr_block->next_block's prev_alloc "
                   "don't match\n");
            return false;
        }
        if (!get_alloc(mmp)) {
            free_block_counter++;
            if (((mmp != heap_start && !get_prev_alloc(mmp)) ||
                 (find_next(mmp) != (block_t *)((size_t)mem_heap_hi() - 7) &&
                  !get_alloc(find_next(mmp))))) {
                dbg_printf(
                    "consecutive free blocks, coalescing issue from line %d\n",
                    line);
                return false;
            }
        }
    }

    if (get_size((block_t *)((size_t)mem_heap_hi() - 7)) != 0) {
        printf("bad prologue footer from line %d\n", line);
        return false;
    }

    for (int i = 0; i < BUCKET_NUM; i++) {
        for (block_t *block = free_seg_list[i]; block != NULL;
             block = block->next) {
            free_block_counter--;
            if (block->next != NULL && i > 0) {
                if (block != block->next->prev) {
                    printf("inconsistent next/prev pointers in free list from "
                           "line %d\n",
                           line);
                    return false;
                }
            }
            if ((size_t)(block) + get_size(block) > (size_t)(mem_heap_hi())) {
                printf("free block goes beyond heap boundaries from line %d\n",
                       line);
                return false;
            }
            if (get_bucket_index(get_size(block)) != i) {
                printf("free block of size %zu in wrong bucket size %d from "
                       "line %d\n",
                       get_size(block), i, line);
                return false;
            }
        }
    }

    if (free_block_counter != 0) {
        printf("free blocks in free list and heap don't match from line %d\n",
               line);
        return false;
    }

    return true;
}

/**
 * @brief Initializes an entirely new heap of memory
 * @return True if the heap was successfully initialized, otherwise false.
 */
bool mm_init(void) {
    dbg_printf("initializing heap\n");
    // Create the initial empty heap
    word_t *start = (word_t *)(mem_sbrk(2 * wsize));
    int bucket;

    if (start == (void *)-1) {
        return false;
    }

    start[0] = pack(0, false, true, true); // Heap prologue (block footer)
    start[1] = pack(0, false, true, true); // Heap epilogue (block header)

    epilogue = start[0];

    // Heap starts with first "block header", currently the epilogue
    heap_start = (block_t *)&(start[1]);

    for (int i = 0; i < BUCKET_NUM; i++) {
        free_seg_list[i] = NULL;
    }

    // Extend the empty heap with a free block of chunksize bytes
    bucket = get_bucket_index(chunksize);
    dbg_printf("init extend\n");
    if (extend_heap(chunksize) == NULL) {
        return false;
    }
    dbg_printf("finish extend\n");

    heap_start->prev = NULL;
    heap_start->next = NULL;
    free_seg_list[bucket] = heap_start;

    // Note: heap_start and block points to the same thing
    return true;
}

/**
 * @brief Allocates a free block of memory in the heap.
 *
 * The function takes in the size inputted and finds a chunk of memory best to
 * allocate.
 *
 * @param[in] size
 * @return The pointer to the newly allocated block.
 * @pre Makes sure the heap is consistent.
 * @post Ensures the heap is consistent and that the block pointer returned
 * points to an allocated block.
 */
void *malloc(size_t size) {
    dbg_printf("mallocing %zu\n", size);
    dbg_requires(mm_checkheap(__LINE__));

    size_t asize;      // Adjusted block size
    size_t extendsize; // Amount to extend heap if no fit is found
    block_t *block;
    void *bp = NULL;
    bool prev_alloc;
    bool is_mini;

    // Initialize heap if it isn't initialized
    if (heap_start == NULL) {
        if (!(mm_init())) {
            dbg_printf("Problem initializing heap. Likely due to sbrk");
            return NULL;
        }
    }

    // Ignore spurious request
    if (size == 0) {
        return bp;
    }

    // Adjust block size to include overhead and to meet alignment requirements
    asize = round_up(size + wsize, dsize);

    // Search the free list for a fit
    block = find_fit(asize);

    // If no fit is found, request more memory, and then and place the block
    if (block == NULL) {
        // Always request at least chunksize
        extendsize = max(asize, chunksize);
        block = extend_heap(extendsize);
        // extend_heap returns an error
        if (block == NULL) {
            return bp;
        }
    }

    // The block should be marked as free
    dbg_assert(!get_alloc(block));
    prev_alloc = get_prev_alloc(block);
    is_mini = get_is_mini(block);

    // Mark block as allocated
    size_t block_size = get_size(block);
    write_block(block, block_size, is_mini, prev_alloc, true);

    // Updates the next blocks header to reflect the allocation status of the
    if (find_next(block) != NULL) {
        write_next_block(block);
    }

    // Updates the epilogue if the block is the last on the heap
    is_mini = asize == dsize;
    if (get_size(find_next(block)) == 0) {
        epilogue = pack(0, is_mini, true, true);
    }

    split_block(block, asize);

    bp = header_to_payload(block);

    dbg_ensures(mm_checkheap(__LINE__));
    dbg_requires(get_alloc(payload_to_header(bp)));
    return bp;
}

/**
 * @brief Frees allocated memory in the heap.
 *
 * The function will mark the block the block pointer points to as free and will
 * then insert the block into the free_seg_list.
 *
 * @param[in] bp
 * @pre Makes sure the heap is consistent.
 * @post Makes sure the heap is consistent.
 */
void free(void *bp) {
    dbg_printf("freeing\n");
    dbg_requires(mm_checkheap(__LINE__));

    if (bp == NULL) {
        return;
    }

    block_t *block = payload_to_header(bp);
    size_t size = get_size(block);
    bool prev_alloc = get_prev_alloc(block);
    bool is_mini = get_is_mini(block);

    // The block should be marked as allocated
    dbg_assert(get_alloc(block));

    // Mark the block as free
    write_block(block, size, is_mini, prev_alloc, false);
    insert_free_block(block);

    if (find_next(block) != NULL)
        write_next_block(block);
    is_mini = size == dsize;

    if (get_size(find_next(block)) == 0) {
        epilogue = pack(0, is_mini, false, true);
    }

    // Try to coalesce the block with its neighbors
    coalesce_block(block);

    dbg_requires(mm_checkheap(__LINE__));
    dbg_printf("freeing done\n");
}

/**
 * @brief Reallocates a new size of a previously allocated block.
 * @param[in] ptr
 * @param[in] size
 * @return The block pointer to the newly allocated block.
 */
void *realloc(void *ptr, size_t size) {
    dbg_printf("reallocing\n");
    block_t *block = payload_to_header(ptr);
    size_t copysize;
    void *newptr;

    // If size == 0, then free block and return NULL
    if (size == 0) {
        free(ptr);
        return NULL;
    }

    // If ptr is NULL, then equivalent to malloc
    if (ptr == NULL) {
        return malloc(size);
    }

    // Otherwise, proceed with reallocation
    newptr = malloc(size);

    // If malloc fails, the original block is left untouched
    if (newptr == NULL) {
        return NULL;
    }

    // Copy the old data
    copysize = get_payload_size(block); // gets size of old payload
    if (size < copysize) {
        copysize = size;
    }
    memcpy(newptr, ptr, copysize);

    // Free the old block
    free(ptr);

    return newptr;
}

/**
 * @brief Allocates a block while simultaneously setting the bytes in that block
 * to zero.
 * @param[in] elements
 * @param[in] size
 * @return The block pointer to the newly allocated block.
 */
void *calloc(size_t elements, size_t size) {
    dbg_printf("callocing\n");
    void *bp;
    size_t asize = elements * size;

    if (elements == 0) {
        return NULL;
    }
    if (asize / elements != size) {
        // Multiplication overflowed
        return NULL;
    }

    bp = malloc(asize);
    if (bp == NULL) {
        return NULL;
    }

    // Initialize all bits to 0
    memset(bp, 0, asize);

    return bp;
}

/*
 *****************************************************************************
 * Do not delete the following super-secret(tm) lines!                       *
 *                                                                           *
 * 53 6f 20 79 6f 75 27 72 65 20 74 72 79 69 6e 67 20 74 6f 20               *
 *                                                                           *
 * 66 69 67 75 72 65 20 6f 75 74 20 77 68 61 74 20 74 68 65 20               *
 * 68 65 78 61 64 65 63 69 6d 61 6c 20 64 69 67 69 74 73 20 64               *
 * 6f 2e 2e 2e 20 68 61 68 61 68 61 21 20 41 53 43 49 49 20 69               *
 *                                                                           *
 * 73 6e 27 74 20 74 68 65 20 72 69 67 68 74 20 65 6e 63 6f 64               *
 * 69 6e 67 21 20 4e 69 63 65 20 74 72 79 2c 20 74 68 6f 75 67               *
 * 68 21 20 2d 44 72 2e 20 45 76 69 6c 0a c5 7c fc 80 6e 57 0a               *
 *                                                                           *
 *****************************************************************************
 */
