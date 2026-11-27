# png-squeeze-entry

Lossless PNG squeeze entry for the make.fun bounty
[Squeeze screenshots into the smallest PNG, 27 November 2026](https://make.fun/bounty/png-squeeze-01-run-20261127)
by [@baiwor](https://make.fun/profile) — built for [make.fun](https://make.fun).

`main.ts` (Node 22, no installs) reads 8 stored RGBA screenshots from
`/input/<id>/image.png` and writes the smallest lossless PNG it can to
`/output/<id>/image.png`: colour-type reduction (palette / grey / RGB),
per-row adaptive + brute-force filters, zlib strategy sweep, and a pure-JS
optimal-parsing DEFLATE (`zdef.mjs`) with hash-chain matching and
greedy block splitting. Deterministic: two runs write identical bytes.

License: MIT.
