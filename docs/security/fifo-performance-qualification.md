# FIFO performance and bounded history candidate

The direct Reqwest qualification at run 46232743034 failed the existing
release gate (100k pushes 1.714518 ms, 100k pops 1.42181 ms; each threshold
is strictly below 1 ms). The paired diagnostic at run 46235875965
independently evaluated the existing mutex FIFO and a Crossbeam adapter.
The fresh-allocation medians were 578014/555392 ns for the mutex FIFO
and 423184/508623 ns for the adapter (push/pop, 31 paired rounds). These
measurements are runner-specific, not a worst-case latency guarantee.

This isolated candidate replaces the mutex FIFO with the already pinned
crossbeam-queue 0.3.12 ArrayQueue. Preserve the public capacity rounding,
reserved slot, FIFO ownership and rejection behavior; no Cargo lock
changes or threshold changes. Size observations sample the queue, not a
reservation. The native tests retain the 6144 sequential traces and
4000 concurrent deliveries. The new checker searches all legal
linearizations of each of 128 completed nine-operation histories,
including push, pop, len, is_empty and is_full, preserving real-time order.
A negative synthetic history validates the checker's rejection behavior.

The same five original release benchmarks run on two runner images.
Both retain raw diagnostics even on failure. Finite histories are not
an unbounded proof of linearizability, progress, or performance. Allocation
layout and memory overhead change with the queue backend; do not infer
identical memory consumption. This candidate must qualify before replacing
the existing implementation.
