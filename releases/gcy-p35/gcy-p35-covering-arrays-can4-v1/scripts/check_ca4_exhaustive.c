/*
 * check_ca4_exhaustive.c
 * Standalone portable C99 exhaustive binary strength-4 covering-array verifier.
 * Checks every C(k, 4) four-column subset for all 16 binary quadruples (0000..1111)
 * using 64-bit bit-parallel word intersections (supports up to 256 rows, 4096 columns).
 *
 * Build (any C99 compiler):
 *   cc -O3 -std=c99 -Wall -Wextra scripts/check_ca4_exhaustive.c -o check_ca4_exhaustive
 * Usage:
 *   ./check_ca4_exhaustive certificates/can4/k348-N170.txt
 *
 * Exit codes:
 *   0 = valid CA(N; 4, k, 2) (0 missing quadruples across all C(k, 4) four-subsets)
 *   1 = uncovered quadruple detected (prints 0-based columns and missing 4-bit pattern)
 *   2 = invalid usage or I/O error
 *   3 = malformed array dimensions, blank line, or non-binary characters
 *
 * Author: Sonny
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAX_WORDS 4
#define MAX_COLS  4096

static uint64_t col_bits[2][MAX_COLS][MAX_WORDS];

int main(int argc, char **argv) {
    if (argc != 2) {
        fprintf(stderr, "Usage: %s <array.txt>\n", argc > 0 ? argv[0] : "check_ca4_exhaustive");
        return 2;
    }
    FILE *fp = fopen(argv[1], "rb");
    if (!fp) {
        fprintf(stderr, "ERROR: cannot open %s\n", argv[1]);
        return 2;
    }

    memset(col_bits, 0, sizeof(col_bits));
    static char line[8192];
    int rows = 0;
    int cols = -1;

    while (fgets(line, (int)sizeof(line), fp)) {
        size_t len = strlen(line);
        int had_newline = (len > 0 && line[len - 1] == '\n');
        if (!had_newline && !feof(fp)) {
            fclose(fp);
            fprintf(stderr, "ERROR: line exceeds buffer length at row %d\n", rows);
            return 3;
        }
        if (len > 0 && line[len - 1] == '\n') {
            line[--len] = '\0';
        }
        if (len > 0 && line[len - 1] == '\r') {
            line[--len] = '\0';
        }
        if (len == 0) {
            fclose(fp);
            fprintf(stderr, "ERROR: unexpected blank line at row %d\n", rows);
            return 3;
        }
        if (cols < 0) {
            cols = (int)len;
            if (cols < 4 || cols > MAX_COLS) {
                fclose(fp);
                fprintf(stderr, "ERROR: column count %d out of range [4, %d]\n", cols, MAX_COLS);
                return 3;
            }
        } else if ((int)len != cols) {
            fclose(fp);
            fprintf(stderr, "ERROR: jagged row length at row %d\n", rows);
            return 3;
        }
        if (rows >= 64 * MAX_WORDS) {
            fclose(fp);
            fprintf(stderr, "ERROR: row count exceeds %d\n", 64 * MAX_WORDS);
            return 3;
        }
        for (int c = 0; c < cols; c++) {
            if (line[c] != '0' && line[c] != '1') {
                fclose(fp);
                fprintf(stderr, "ERROR: non-binary character at (%d, %d)\n", rows, c);
                return 3;
            }
            int bit = (line[c] == '1') ? 1 : 0;
            col_bits[bit][c][rows / 64] |= (uint64_t)1ULL << (rows % 64);
        }
        rows++;
    }
    fclose(fp);

    if (rows == 0 || cols < 4) {
        fprintf(stderr, "ERROR: empty or under-sized array\n");
        return 3;
    }

    long long holes = 0;
    long long sets_visited = 0;
    uint64_t p2[4][MAX_WORDS];
    uint64_t p3[8][MAX_WORDS];

    for (int a = 0; a < cols; a++) {
        for (int b = a + 1; b < cols; b++) {
            for (int p = 0; p < 4; p++) {
                for (int w = 0; w < MAX_WORDS; w++) {
                    p2[p][w] = col_bits[p >> 1][a][w] & col_bits[p & 1][b][w];
                }
            }
            for (int c = b + 1; c < cols; c++) {
                for (int p = 0; p < 8; p++) {
                    for (int w = 0; w < MAX_WORDS; w++) {
                        p3[p][w] = p2[p >> 1][w] & col_bits[p & 1][c][w];
                    }
                }
                for (int d = c + 1; d < cols; d++) {
                    sets_visited++;
                    for (int p = 0; p < 16; p++) {
                        int hit = 0;
                        for (int w = 0; w < MAX_WORDS; w++) {
                            if (p3[p >> 1][w] & col_bits[p & 1][d][w]) {
                                hit = 1;
                                break;
                            }
                        }
                        if (!hit) {
                            holes++;
                            if (holes <= 16) {
                                printf("UNCOVERED cols=(%d,%d,%d,%d) pattern=%d%d%d%d\n",
                                       a, b, c, d,
                                       (p >> 3) & 1, (p >> 2) & 1, (p >> 1) & 1, p & 1);
                            }
                        }
                    }
                }
            }
        }
    }

    printf("CA4_EXHAUSTIVE rows=%d cols=%d sets_visited=%lld holes=%lld status=%s\n",
           rows, cols, sets_visited, holes, holes == 0 ? "PASS" : "FAIL");
    return holes == 0 ? 0 : 1;
}
