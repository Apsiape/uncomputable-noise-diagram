The finite-machine supplement
to "Undecidability of symmetry breaking at low positive temperatures in one classical
finite-range lattice model", version 7.0.0
Seth Douglas and Nidhal Mghirbi
Archive (paper and supplement, all versions): https://doi.org/10.5281/zenodo.24147268

This package contains one finite-machine realization of the rule described in Sections 6
and 8, the symbolic counts, and the programs that compute the counts, the control graph
and the correspondence of the listed bytes with the descriptions. Section 6.7 and
Appendix A.1 of the paper say what the paper takes from it. The directory proofs/ proves
the implementation lemmas (I1)-(I5) of Section 6.7 for this completion by written
arguments; proofs/README.md says what each written argument proves and which computed
facts it uses. The private claims (I6)-(I8) of the stored-sign rule are proved in the
directory proofs/ (see the last section of this file).

Section numbers. This file, CONSTANTS-LEDGER.md, proofs/README.md, proofs/HALTING.md and
proofs/EVALUATOR-PROOF.md cite the paper in the numbering of version 7.0.0, with labels of
its source where helpful. The "source" fields of LISTINGS/ and the program comments cite it
in an earlier numbering, which version 7.0.0 changed as follows, the numbering inside
each section being unchanged: Section 1 is now Sections 1, 2 and 4 (the universal machine
and its unary input are in Section 2.1); Section 3 is Section 6 (3.1-3.7 are 6.1-6.7,
Lemma 3.1 is Lemma 6.1); Section 4 is Section 8 (4.1-4.4 are 8.1-8.4); Section 5 is
Section 9 (Proposition 5.4 is Proposition 9.4, Lemma 5.k is Lemma 9.k); Section 6 is
Section 10 (Lemmas 6.1-6.6 are 10.1-10.6); Section 7 is Section 19; Section 8 is
Section 11 (Theorem 8.1 is Theorem 11.1, Lemma 8.2 is Lemma 11.2); Sections 9, 10, 11,
12 and 13 are Sections 15, 16, 17, 18 and 20; Section 14 is Appendix D; Appendices A-C
are unchanged. The stored-sign rule, which that numbering did not cover, is in Section 7
(the wrapped rule; the singleton immunity of the helper gates is Lemma 7.3) and Section 12
(the proof of Theorem A; the whole-bundle coalescence of proofs/HALTING.md is
Proposition 12.8 in Subsection 12.3).

Notation. The paper writes the clock period as Gamma; this package, its listings, its
programs and their outputs write it T (T = Gamma in the paper).

What the package establishes:

  Listed. The universal machine U is a one-ended machine with five letters and 1,509
  states, given by its full table of 7,545 entries; on input n in unary it runs the
  three-counter program coded by the binary digits of n. The native rule is given by
  guarded-command tables for bonds, structural updates, births, the verifier and the
  ballot, by its schedule as a table of counts, by the packet layout as an ordered list
  of 22 fields, and by the fourteen-step repetition program. The evaluator is one program
  of 44,390 sixteen-octet rows over an instruction set of 14 opcodes and 12 word
  operations. It is the same string for every w and every rank. The rule holds this
  string as immutable data, reads it with a QUOTE instruction, and its preamble copies
  it to the tape.

  Counted. One represented update takes at most R * max(2w+9, 8065, 695) * (J+1342) Main
  cycles on every input of an initialized run (one head, started by INIT), with
  R = 44,390 and packet body J letters, J <= 3w + 229 at w = 10^10, where the bound is
  26,634,001,406,719,100,627,630,210, less than 2.7 * 10^25. One repetition takes
  36 P_0 + 37 Main cycles outside the evaluator. Hence the allowance 64 P_0 + w^64 holds
  at w = 10^10, and the same counts hold at every rank. The bound concerns an initialized
  run with one head on the executing tape. The data alphabet has exactly
  N_data = 1 + T * 16 P_0 * 5 W_0 * (1 + 5 W_0)^11 * 2^8 * 44392 * 10368 * (M+1)^2 * W_0^20
  symbols, W_0 = 2^(l_0).

  Comparisons. The numerical comparisons are exact integer comparisons, including
  comparisons that use prefactors from the constants ledger. They concern the path bound,
  the reservations, 3^w <= T < 2^(2w), the Shrink(0) fraction, the scalar rows of Table
  A.1 of the paper and N. Functional correctness and the 76 division loop bounds are
  proved in proofs/ by written arguments.

  Written and computed parts. The correspondence between the listed bytes and the
  descriptions is computed by proofs/audit.mjs; the correspondence between the
  descriptions and the native rule is proved by written case analysis in proofs/. By the
  implementation lemmas proved in proofs/, the completions listed below preserve the
  intended clean-row calculation.

  By description. Nothing in the listed machines remains by description. The correctness
  and job bound of the receiver head are proved in proofs/RECEIVER-AND-LAYOUT.md. The
  physical field layout is listed in factored form; its projections and counts are
  proved there.

  Not covered. The listings and counts concern the deterministic rule. The probability
  and organization estimates of Sections 8 to 10 of the paper are not covered by them.
  The explicit numerical admission of the tuple is conditional on the prefactors in
  CONSTANTS-LEDGER.md and on the completeness of the stencil inventory of Appendix B of
  the paper. Theorem A of the paper fixes these values in the listed wrapped rule and is
  proved relative to its stated hypotheses; the existence proofs for Theorem 2.2,
  Corollary 2.3 and Theorem C use admissible parameter choices.

The two conditions on the tuple. (i) The inequalities behind the helper counts and n_0
(reader error, reset, short and long events, nested sums) are integer comparisons of
prefactors such as 2^89 p^30 and 2^100 sqrt(p) that are derived only in
CONSTANTS-LEDGER.md; the lemmas of the paper have unnamed constants. (ii) The stencil
inventory of Appendix B of the paper must be complete. The receiver's job time
R_job(L) <= 2^15 L^2 (b_L+1)^2 and the size S_work of its work alphabet come from the
receiver listing and are proved in proofs/RECEIVER-AND-LAYOUT.md.


FILES

LISTINGS/U.json               full transition table of U (1,509 states, 5 letters)
LISTINGS/U.md                 what U does, the register invariant, universality, the nine
                              parameter words of its bit-plane form
LISTINGS/control.json         native rule: bond grades, structural updates, bids, births,
                              and the schedule as a table of counts
LISTINGS/verifier.json        verifier epochs and the ballot
LISTINGS/serializer.json      the packet layout, 22 fields in order
LISTINGS/repetition.json      the fourteen steps of one repetition
LISTINGS/typed-tape.json      row format (16 octets), the 14 opcodes, the 12 word
                              operations, word slots
LISTINGS/evaluator.json       manifest of the evaluator: sizes, entry code, guards
LISTINGS/compact-evaluator.json   the evaluator program, 44,390 rows
LISTINGS/compact-quote.hex    the same program as the quoted byte string (710,240 octets,
                              694 blocks of 64 rows)
LISTINGS/structural-tape.json, LISTINGS/structural-quote.hex
                              the structural part alone (3,329 rows)
LISTINGS/receiver.json        the receiver head as source rows and macros
LISTINGS/receiver.rows.json   the compiled receiver table at w = 10^10, n_0 = 10^6

universal-machine.mjs         generator of U.json; bit-plane form of U
structural-tape.mjs           generator of typed-tape.json and of the structural listing
compact-evaluator.mjs         generator of the evaluator program and its quotation
receiver-machine.mjs          compiler of the receiver table
receiver-replicas.mjs         replica products, plurality, raw proposals of the receiver
typed-tape.mjs, word-tape.mjs, represented-tape.mjs
                              the tape machine: native rows, word operations by halves,
                              represented dispatch
native-machine.mjs            the native rule evaluated directly from the listings
packet-machine.mjs            packet codec; loader of the listings. The packet codec and
                              verifier keep directional counts as BigInt on materializable
                              inputs.
repetition-machine.mjs        the repetition program
evaluator-primitives.mjs      promotion of the read-only parameter, half-word primitives
physical-rule.mjs             offsets of the logical roles in the physical symbol
check-tuple.mjs               control graph of the evaluator; Appendix A.1 at w = 10^10
check-costs.mjs               receiver states, stride, repetition and clock comparisons

TUPLE.md                      the explicit tuple and the clock, with its two conditions
COSTS.md                      the count of the evaluator, the repetition, the rank lift,
                              the receiver job time and the alphabets
CONSTANTS-LEDGER.md           explicit forms of the parameter inequalities and of the
                              probability prefactors that TUPLE.md relies on

proofs/                       proofs of (I1)-(I5): README.md, EVALUATOR-PROOF.md,
                              GEOMETRY-LITERALS.md, LOOP-BOUNDS.md, RECEIVER-AND-LAYOUT.md;
                              native-rule.mjs (the rule as numbered guarded commands);
                              audit.mjs and the programs it uses; kernel-listing.mjs,
                              tuple-literals.mjs, receiver-check.mjs; results/ (the kernel
                              listing and the literal values at the tuple). Proofs of
                              (I6)-(I8): README-PRIVATE.md, PRIVATE-PROGRAM.md, HALTING.md
                              and private-program/ (see the last section of this file)

run-all.sh                    regenerates the listings and runs the programs whose output
                              the written arguments use; logs in OUTPUT/

The "source" fields inside the hand-written listings name, in the earlier numbering, the
sections of the paper that they implement; in version 7.0.0 these are: control.json,
Sections 6.1 and 6.2; serializer.json, Sections 6.1 and 6.3; repetition.json, Section 6.3;
verifier.json, Section 6.4 and the proof of Lemma 9.11; evaluator.json, Section 6 and
Appendix A.1; receiver.json, Sections 8.2 and 8.3. The
locators of CONSTANTS-LEDGER.md name LaTeX source files of the paper.


HOW TO RUN

Node.js 24; no packages. From this directory:

  bash run-all.sh

or one command at a time (each prints its result and exits with status 0 on success):

  node universal-machine.mjs
  node structural-tape.mjs
  node compact-evaluator.mjs
  node receiver-machine.mjs 10000000000 1000000 LISTINGS/receiver.rows.json
  node check-tuple.mjs
  node check-costs.mjs
  node proofs/tee.mjs proofs/results/certificate.txt proofs/audit.mjs --core
  node proofs/kernel-listing.mjs
  node proofs/tee.mjs proofs/results/tuple-literals.txt proofs/tuple-literals.mjs
  node proofs/receiver-check.mjs
  node proofs/private-program/audit.mjs
  node proofs/private-program/forms.mjs
  node proofs/private-program/literals.mjs

The runner stops and exits nonzero when a command fails, naming its log. The four
generators rewrite U.json, typed-tape.json, structural-tape.json, structural-quote.hex,
compact-evaluator.json, compact-quote.hex and receiver.rows.json and reproduce them byte
for byte; the other files of LISTINGS/ are written by hand and are read by the programs.
proofs/run-proofs.ps1 and proofs/private-program/run.ps1 run the programs of their
directories in PowerShell.

What the status words in the outputs mean. In check-tuple.mjs and check-costs.mjs a line
"holds:" reports an integer comparison that the program computed and that is the
inequality named in the line. A line COMPONENT CHECK (check-tuple.mjs) evaluates only the
supporting integer conditions written out in the line, for example "Positive alphabet
factors: Q >= 2, F >= 1, ..."; the argument that links them to the estimate named after
the semicolon is in TUPLE.md, COSTS.md or CONSTANTS-LEDGER.md. Four lines of
check-tuple.mjs are of this kind: the repetition-plan line, the alphabet-factor line, the
reader-bin line and the forgetting-slack line. The lines of the last group of
check-tuple.mjs compare explicit prefactors copied from CONSTANTS-LEDGER.md; that those
prefactors suffice for the lemmas of the paper remains an explicit assumption on the
numerical tuple.

The control graph. The cost count uses the shape of the control graph computed by
check-tuple.mjs (260 loops, one backward edge each, none nested); that each division loop
runs at most 2w + 9 times is proved pair by pair in proofs/LOOP-BOUNDS.md, every dividend
being range-guarded or derived from range-guarded values; proofs/audit.mjs extracts the
pairs and their multiplicities from the program.


COMPLETIONS OF THE PROSE OF SECTION 6

Section 6 of the paper describes the machines in prose. Where the prose allows more than one
reading, the listing had to choose. Each entry gives the section, what the prose leaves
open, the completion that the listing makes, and the sentence written for the paper
(formulas in LaTeX notation); the paper carries these sentences, in some places with a file
of this package named in them. By the implementation lemmas proved in proofs/, the
completions preserve the intended clean-row calculation.

1. Section 6.1 and 6.3. Open in the prose: The opening can be read as providing a native
    empty symbol in addition to Dead. The packet alphabet separately needs message-empty and
    a playable encoding of Dead.
    Completion in the listing: There is one native vacancy, Dead. Message-empty is distinct
    from the five live packet tags.
    Sentence for the paper: "The native data field is either Dead, also called vacant or
    empty, or a live tuple. A message field has a separate message-empty value. A neutral
    packet for Dead consists of live letters."

2. Section 6.1. Open in the prose: Extended old addresses can be used literally or
    normalized before the structural tests. Shrink depth is unspecified on forged extended
    addresses.
    Completion in the listing: All grades, directional tests and signed endpoint depths use
    old addresses. A survivor normalizes after tests on an ordinary tick, including the last
    old-age withdrawal.
    Sentence for the paper: "Compute each bond and face predicate from its old integer
    addresses. Use signed differences \(\pi\) and \(P-1-\pi\) for the respective Shrink
    depths. Normalize a surviving address after the old-address tests on entry to ordinary
    work and on each ordinary update."

3. Section 6.1. Open in the prose: Recruitment can interact with ordinary mail or verifier
    writes on the same tick.
    Completion in the listing: Check old vacancy, the donor's old instruction and legality,
    then opposite-clock compatibility. Left wins a tie. No old incoming scratch attaches to
    a birth.
    Sentence for the paper: "An accepted birth uses the donor's next age, the proposed
    address and the neutral retained letter for that offset. The newborn's scratch is
    default apart from the provisional marker prescribed here. All other updates at the site
    are suppressed on the birth tick."

4. Section 6.2. Open in the prose: The active Shrink date within a stretch, inter-service
    duration and exact verifier dates are free.
    Completion in the listing: Active Shrink is last in each stretch. Choose the schedule in
    TUPLE.md, with \(4w^6\) Main cycles before input, \(P\) between repetitions and
    \(4w^6+10\) after.
    Sentence for the paper: "Use the last Main cycle of each \(q\)-cycle Shrink stretch. Use
    the service, repetition and verifier dates defined by the displayed clock in the finite-
    machine supplement."

5. Section 6.3. Open in the prose: The prose leaves the opcode alphabet, local scratch,
    instruction encoding and reject handling implicit.
    Completion in the listing: Use the 16-octet typed rows, eight word tracks and \(Q,F\) in
    the listing. Reserved byte fields are zero. Head 0 is absent and head 1 is stationary
    reject.
    Sentence for the paper: "Use the fixed row format and track order in the evaluator
    listing. A row with an invalid opcode, selector, operand or jump gives stationary
    reject. The absent mark produces no request."

6. Section 6.3. Open in the prose: A moving mark could carry its local input/result/scratch
    fields or only operands. It is unclear what a losing source retains.
    Completion in the listing: Only \(a,b,r\) move. Local writes persist. Deliver the
    winner's mark and three words after those writes. Evaluation is confined to the ordinary
    central fifth with exact same-age links.
    Sentence for the paper: "Each old head performs its local writes and issues a mark and
    \(a,b,r\) with its desired direction. Drop requests across work barriers or incompatible
    old links. Resolve competing requests in the order stationary, from left, from right,
    and install only the winning mark and moving words after the local writes."

7. Section 6.3. Open in the prose: The searchable clock and address constants could be
    constructed on the tape or supplied by immutable geometry literals.
    Completion in the listing: GEOMETRY loads the bounded constants calculated from \(w\),
    the stated schedule and the listing. SEEK moves at unit speed to a relative slot or a
    local-word target. QUOTE and U_TABLE select fixed literal data.
    Sentence for the paper: "In addition to word ALU rows, allow local loads of the declared
    latches and the immutable geometry, quotation blocks and \(U\) table, as enumerated in
    the listing. Each selector has a bounded alphabet and all geometry literals are
    identical across ranks."

8. Section 6.3. Open in the prose: Tag numerals, word widths and scratch reuse were
    unspecified.
    Completion in the listing: Live tags 1–5 are Pad, Bit0, Bit1, Low and High. Letter
    selectors have three bits. Scalars are little endian with domain-minimal bit widths.
    Outside the body are live zero pads. The neutral packet is live and canonical. Actual
    Dead writes empty everywhere.
    Sentence for the paper: "Use the ordered layout in the serializer listing, with scalar
    tags \(2,3\), half-word tags \(4,5\), and zero Pad tag 1. Encode a bounded integer in
    exactly the bit length of its largest code. The body is centered using the lower integer
    starting offset."

9. Section 6.3. Open in the prose: A zero discriminant with noncanonical body parses as Dead
    either way, while accepting the syntax as valid would change diagnostics.
    Completion in the listing: The packet codec of packet-machine.mjs diagnoses misformatted neutral bodies.
    Compact EVAL only needs the parsed value, so it exits that input on any discriminant
    other than a live Bit1 with zero payload. It separately checks every legal live record.
    Sentence for the paper: "A canonical neutral record has a zero discriminant and all-zero
    scalar and half-word payloads. Every failed parse denotes Dead. Once an evaluator has
    determined that an input denotes Dead it may omit further diagnostics for that input."

10. Section 6.3. Open in the prose: Missing transport links, live-tag ties, addressed writes
    on old extended slots and reuse of validation tracks need total rules.
    Completion in the listing: Fresh injection overwrites the chosen direction everywhere
    and only old ordinary positions match source/receive fifths. Shifts cross positive old
    bonds, including exact eligible wraps. Missing links erase mail or insert invalid
    gathered data. Work joins and flag spreads use exact ordinary in-fifth links. Preserve
    votes in lane 0, carry outer packets in lane 1, and retain the three tags and invalid
    bits during INIT.
    Sentence for the paper: "Validate the voted letters locally and spread invalid in each
    ordinary supplied fifth. Keep those votes in validation lane 0. Move the two gathered
    records sequentially in lane 1 and preserve the outer bad bits until INIT. A missing
    mail link supplies empty, and a missing gathered validation link supplies invalid. All
    addressed stores and same-fifth broadcasts use old ordinary positions."

11. Section 6.3 and 6.4. Open in the prose: The vote rule can be implemented by the
    distinct-letter test or a count of live inputs.
    Completion in the listing: First test literal equality, including the empty letter. A
    genuine three-way tie then always has at least two live letters, and the first live one
    wins.
    Sentence for the paper: "Any repeated letter wins, including a repeated message-empty
    letter. In a three-way tie use the first nonempty letter when at least two are live, and
    otherwise use message-empty. A ballot with empty winning payload uses the fixed live
    Pad."

12. Section 6.3 and 6.5. Open in the prose: A read-only literal and old mutable latches can
    be conflated, or the promoted guard can be reached before or after packet input.
    Completion in the listing: The actual addressed LOAD and unit transfers gather the
    literal and three words independently of old latch contents. Promote and halt-check
    before the represented parse. Represented addressed LOAD uses only the true promoted
    values. Native LATCH on a running tape reads its actual old mutable latch.
    Sentence for the paper: "Distinguish a program LOAD from an elementary LATCH row. The
    former installs true operands at the declared addresses. The latter reads the indicated
    old local latch. Promotion and the halted test precede access to the represented packet
    records."

13. Section 6.3 and 6.4. Open in the prose: The last verifier shift, saturation and ballot
    priority require exact fine-date choices.
    Completion in the listing: One reset, one injection plus \(M\) shifts per epoch, compare
    after the final shift, saturate both counters, retain activation, and give the ballot
    priority with scratch reset.
    Sentence for the paper: "On fine ticks after reset, use the residue modulo \(M+1\) to
    select inject at residue zero and the two shifts otherwise. At residue \(M\) test the
    new counts. Ballot reads the old active bit with priority, resets all scratch and
    preserves the two structural bits on a live survivor."

14. Section 6.3. Open in the prose: Self-quotation and reconstruction were left implicit.
    Completion in the listing: The byte string is explicit and immutable. INIT selects entry
    code 2. The preamble puts the quotation into 694 disjoint blocks. Represented EVAL
    actually decodes the selected old row from that copy.
    Sentence for the paper: "Use the supplied byte string \(p_{\rm prog}\), partitioned into
    padded 64-row word blocks. Initialize the head to code 2 and have its preamble
    reconstruct the quotation in the declared interval. To evaluate a running represented
    head, decode its one old row from the reconstructed data and issue its local effects."

15. Section 6.3, 6.5 and Appendix A.1. Open in the prose: The minimum family word width was
    left open above the printed lower bound.
    Completion in the listing: The width of the single rule already exceeds \(8192\) and
    \(2w+8\). Use \(\max(8192,2w+8,n+1)\) for the separate family so a lower word holds an
    entire quote block and all bounded scalars.
    Sentence for the paper: "For this concrete evaluator choose a base word width at least
    \(\max(8192,2w+8)\), also at least \(n+1\) for a hardwired input and \(m_h+4\) for the
    single rule. The rank lift doubles this width and leaves all scheduling and raw-flag
    geometry unchanged."

16. Section 2.1 and 6.5. Open in the prose: \(U\), its unary front end, state representation
    and boundary convention were free.
    Completion in the listing: Use the five-letter, 1,509-state machine. It interprets the
    binary digits of the unary count by repeated division, with cell-zero clamping. Use nine
    parameter words in the declared order.
    Sentence for the paper: "Take \(U\) to be the one-ended machine in the finite listing,
    on consecutive input strokes beginning at cell zero. Interpret its four nonblank planes,
    head and numeric state by their listed codes. A left move at cell zero keeps the head
    there."

17. Section 8.2. Open in the prose: A first-replica tie can mean the very first replica or
    the earliest one among tied plurality values.
    Completion in the listing: Select the first occurrence among maximum-frequency values,
    using the entire work ordinal.
    Sentence for the paper: "On a plurality tie choose the first replica, in the fixed
    replica order, whose decoded value is among the maximum-frequency values. Compare the
    full work symbol."

18. Section 8.2. Open in the prose: The mode-edge memory can be put on a wall or in adjacent
    open work.
    Completion in the listing: Use delayed mode and a launch arm in the first open site.
    Walls keep canonical work. CLEAN, barriers, no relaunch while already RUN and conflict
    reset follow the receiver listing.
    Sentence for the paper: "Store the delayed boundary mode and launch arm in the first
    open cell. A wall, a new wall or a reached CLEAN wave clears local work. A CLEAN-to-RUN
    edge arms one launch, and a RUN refresh alone leaves it unarmed."

19. Section 8.2 and 8.3. Open in the prose: Literal overflow, period overflow, display
    blanking and publication dates are unspecified.
    Completion in the listing: Reject an overlarge literal early, cap period at \(L+1\),
    publish bin validity at the boundary and write displays when visited. Blank exports
    zero. Launch requires \(\ell+1\) sites.
    Sentence for the paper: "Reject once the growing launch literal exceeds the available
    bin bound. Cap the period at \(L+1\), which has the correct stripe phase at every in-
    segment distance. Declare the index at the boundary and publish each bit when visited. A
    blank display exports zero. Stop a launch when the final right-move square is
    unavailable."

20. Section 6.6 and 8.3. Open in the prose: Role order, replica group blocks and whether
    probe offsets introduce symbol fields are free.
    Completion in the listing: Assign consecutive disjoint offsets with data at zero and one
    final spare. Probe roles use the one raw bit of their physical site. Give each channel
    its own receivers.
    Sentence for the paper: "Order reference probes, reference replicas and private receiver
    groups consecutively for each channel, as in the physical projection listing. Only
    stored replica roles add alphabet factors. Read all probes from the raw-bit field of
    their assigned physical site."

21. Section 6.3. The evaluator reads the three packet-invalid bits only at the anchor cell
    u, relying on the spread performed before evaluation.

22. Section 6.3. The copy of the quotation sets the flags of the 694 quotation cells to
    zero.

23. Section 6.3. The head writes two fields of its cell besides the word tracks: the result
    tag, kept in the flags of the cell (opcode TAG_OUT), and the invalid bit of the cell
    (opcode PUBLISH). The instruction set also has SET, FLAGS and TAG.

24. Section 6.3. A head standing outside the central fifth is deleted at the next evaluation
    instruction, and heads do not move at any other instruction.

25. Section 6.3. The endpoint tests that the prose allows are not in the instruction set;
    the program does not use them.

26. Section 6.3. The quotation is not a fixed-point construction. The program text is
    immutable data of the rule, read by the opcode QUOTE and copied to 694 cells; the
    meaning of QUOTE is defined for an arbitrary string.


THE PRIVATE PROGRAM OF THE STORED-SIGN RULE (DIRECTORY proofs/)

  Proved. proofs/PRIVATE-PROGRAM.md proves the private claims (I6)-(I8) of Section 6.7
  by induction over the listed instructions: entry and exit assertions for every region of
  the 23,169-row ROM, four loop forms, the represented EVAL instruction on arbitrary legal
  old heads, and the time bound 2(23169)(W+1)^2(J+L+1226) < 2^126 EVAL ticks for a clean
  initialized execution. Table L gives each of the 25 literal names the program reads as a
  formula in the paper's parameters, with its value at the tuple; Table C ties the
  executable rank-zero tick to the guarded commands. proofs/HALTING.md proves the
  whole-bundle coalescence used by the halting clause (Proposition 12.8 of the paper),
  relative to the estimates it imports.

  Computed. proofs/private-program/run.ps1 runs the structural decoding of all rows
  (audit.mjs), which writes the annotated listing results/annotated.txt and the row
  coordinates results/coordinates.json; the loop and field forms (forms.mjs), which match
  every scan, shift and division to that listing; and the literal binding (literals.mjs),
  which computes the 25 names of Table L from their formulas, evaluates them exactly at the
  tuple, and compares them with the values that the program's own generator gives at the
  fixture and at the smaller admissible clocks of the production schedule.

  By written argument. At w = 10^10 the literal formulas are bound to the generator's code
  line by line in PRIVATE-PROGRAM.md; the correspondence of the executable rank-zero tick
  with the guarded commands is Table C; the public completion is admitted.
