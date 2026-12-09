# Convex geometry of empty and underfilled windows in an ideal Fermi gas

This Lean formalization covers the fixed-body results in C181 Broad v0.7 Pass B2, by Mark Gladden. The adopted manuscript has SHA-256 `890e8e1da4b3df5e9656a449d12cc3bccb981816d8ef4d844e9c1aedbcb99486`. [Manuscript](paper/c181_broad_v0_7_pass_b2.pdf)

- **Theorem 1.** The fixed-body hard-hole rate for full-dimensional compact convex spatial and momentum bodies with the stated ordinary determinantal data. The action satisfies the strict shape comparison, positive-homothety equality criterion, and affine covariance.
- **Theorem 2.** A canonical confinement profile, uniquely determined across admissible caps, relates its moments to Cartesian-power hard-hole actions. The result gives negative counting-field pressure, its variational dual, and the exact-count and lower-tail limits for integer quotas at subtypical density under the stated determinantal count laws.
- **Theorem 3.** The negative-field pressure obeys weak and strict root inequalities when the spatial or the momentum body varies, together with the printed scaling relation.
- **Corollary 3.** The native counts in the two experiments are compared at a common absolute subtypical quota, including zero. Reflection symmetrization gives the strict comparison under the printed nonsymmetry hypothesis. For a spherical momentum sea, the ball comparison is strict unless the original spatial body is a translated ball.

The paper separately describes a rectangle experiment and its scoped formalization. This package adds the fixed-body scope above. The single Comparator configuration uses a Mathlib-only Challenge for the common model and eight selected targets. The Solution imports their checked proof library. [Comparator](comparator.json) · [Proof provenance and attribution](PORT.md)
