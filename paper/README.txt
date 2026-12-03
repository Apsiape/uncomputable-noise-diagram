Undecidability of symmetry breaking at low positive temperatures in one classical finite-range lattice model
Temperature is the only input
Seth Douglas and Nidhal Mghirbi
Version 7.0.0, December 2026

The construction uses the five implementation lemmas (I1)-(I5) of Section 6.7,
which the finite-machine supplement proves for its listed completion
(directory proofs/ of the supplement). The three private lemmas (I6)-(I8) of
the stored-sign rule, stated in Section 6.7, are proved in the supplement
(proofs/PRIVATE-PROGRAM.md) for the tuple that Theorems A and B fix; Theorem B
lists them among its hypotheses. Section 2.6 gives the status and main
dependencies of the headline results and the listed auxiliary results: proved
from their own hypotheses, proved using the implementation lemmas, or
conditional on a named import.

Build from this directory with three passes:

pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex

No bibliography program, external images, installation or shell escape is
required; every figure is drawn with TikZ. abstract.txt is the exact LaTeX
abstract. The changes from version 6.0.0 are in RELEASE-NOTES.md.

The results. Theorem A: under its construction hypotheses, one interaction on
the square lattice, with energies 0 and 1, has, for every program n >= n_1 (a
fixed index), exactly one Gibbs state on the window of a halting program and,
on the others, two translation-invariant Gibbs states in which an on-site spin
has means at least 1/2 and at most -1/2, exchanged by its spin flip; the
alternative holds on a relatively open set of equal-spectrum energy tables,
which keep the model a noisy automaton. Corollary 2.1: deciding the phase at a
rational inverse temperature promised to lie in the window of a program
n >= n_1 is Turing equivalent to the halting problem.
Theorem B: at a fixed tolerance 0 < theta <= 1/2, on halting windows of
programs that halt after at least three steps, the forgetting time and the
crossover radius of that model have lower bounds exponential in the running
time of the program, and no total computable function of the rational inverse
temperature bounds either on the promised halting windows; above the thermal
rank the time exponent equals the halted rank and, under the spatial
hypotheses of Theorem B(ii), the radius exponent is at most 1.631 times it,
up to additive constants.
Theorem S: small symmetric changes of the energies can remove the signed
magnetization gap or produce coexistence. Theorem 2.2 (the
automaton on the line), Corollary 2.3 (the blocked and doubled lattice model)
and Theorem 2.4 (the running-time law for them) need only (I1)-(I5). Part IV
states and proves the further results built on Corollary 2.3: the
nearest-neighbor pair form (Theorem 14.1), decay of correlations (Corollary
14.2), heat and field measurements (Theorem 14.3), disorder (Theorems 14.4
and 18.10), effective openness (Theorem D, Corollary 14.5), the fixed-rate
family (Theorem C) and closed windows (Theorem 14.6). Appendix D treats
perturbations of the blocked and doubled model.

Status of the main theorems. Theorem 9.1, on which Theorem 2.2 and Corollary
2.3 rest, uses five numbered implementation lemmas (Section 6.7): functional
correctness and resource bounds of machines that the text specifies by
description. The finite-machine supplement (the directory
../supplement/ of this archive) lists
one completion of the descriptions and proves the five lemmas for it by
written arguments, which use the correspondence of the listed bytes with the
descriptions and the values of the 42 geometry literals, computed from the
listing by its program proofs/audit.mjs. The private lemmas (I6)-(I8) are proved in the supplement line by line over the
listed 23,169-row private program. The explicit numerical admission of the
tuple (w = 10^10, n_0 = 10^6) is conditional on the prefactors in
CONSTANTS-LEDGER.md and on the completeness of the stencil inventory of
Appendix B. Theorem A fixes these values in the listed wrapped rule and is
proved relative to its stated hypotheses; the existence proofs for Theorem
2.2, Corollary 2.3 and Theorem C use admissible parameter choices. Theorems
A, B and S and their
status lines are in Section 2; Figure 3 shows on which results their proofs
rest. The supplement is in ../supplement/.

Named imports: the variational principle for translation-invariant Gibbs
measures (Friedli-Velenik, Chapter 6) in the pressure comparisons of
Appendix D and in Proposition D.25(iii); the Tarski-Seidenberg theorem
(Bochnak-Coste-Roy) in Proposition D.23; the planar Ising transition and
the Aizenman-Higuchi theorem in Theorem D.17; the Hermite-Lindemann theorem in
Theorem 2.4(c) at rational inverse temperatures; Perron's theorem for positive
matrices in Theorem S(5) and in Proposition D.22, and through it in
Propositions D.23 and D.25(ii).

The strict square certificate behind Theorem D, the halting part of
Theorem 14.3 and Proposition D.6 (Lemma 20.2) is proved in the paper from
the weak-mixing estimate; no outside mixing theorem is a step of a proof.

Theorems G, H and I of version 4.0.0, with their programs and certificates,
remain in that version: https://doi.org/10.5281/zenodo.24608702

Archive: https://doi.org/10.5281/zenodo.24147268

Text and documentation: CC BY 4.0. See ../RIGHTS.md.

Programs (Python 3 standard library only):
`python programs/numeric_checks.py` evaluates the 19 explicit numerical claims of the material new
in version 5.0.0, in rational arithmetic or by finite-precision decimal comparisons as indicated in
the program, and prints each claim with whether it holds. Items 3 to 11 concern the material now in the
companion paper; item 13 is the inequality of Lemma 15.2, (2 rho + 1)^2 / L^2 + m^2 / 2 < m^2 for
large L.
`python programs/footprint.py` computes the protected footprint of Appendix B.3 (Table 13) from the
declared stencils of the one-rank argument, a topological order of the call relation and the longest
dependency path, and compares the result with the allowance 608 of Lemma 9.5(b) (it also prints a
comparison of the periods with 228, a slack figure that enters no inequality of the paper).
`python programs/check_constants.py` evaluates in exact integer arithmetic, at w = 10^10, 46 scalar
inequalities of the construction (Appendix A.1, Table 9), a clock envelope for the allowance
64 P_0 + w^64 Main cycles per repetition and a helper envelope for one choice of the helper
counts; its output is programs/check_constants_output.txt. Groups 2 and 3 are numerical
reservations. Functional correctness, the receiver job-time premise and the explicit
probability prefactors have the status given in Section 6.7 and Appendix A.1.
`python programs/toy_figure.py` computes the toy history of Figure 4 (a noisy majority-of-three
rule on a ring of 48 sites, 32 steps, noise rate 0.1, seed 1) and writes fig-toy.tex, the TikZ code
that main.tex includes. The paper writes the clock period as Gamma; the programs and their outputs
write it T.
