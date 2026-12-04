/* start.S - minimal bare-metal entry for the MCP core (hart 0 only).
 * Skip this file if the existing Ara BSP already provides crt0. */
    .section .text.start, "ax"
    .globl _start
_start:
    csrr  t0, mhartid
    bnez  t0, park
    .option push
    .option norelax
    la    gp, __global_pointer$
    .option pop
    la    sp, __stack_top
    /* zero .bss */
    la    t0, __bss_start
    la    t1, __bss_end
1:  bgeu  t0, t1, 2f
    sd    zero, 0(t0)
    addi  t0, t0, 8
    j     1b
2:  call  main
park:
    wfi
    j     park
