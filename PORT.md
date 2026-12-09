# Proof source and reuse

The package carries the C181 Broad v0.7 Pass B2 fixed-body proof, including the accompanying confinement-profile, counting-field, and geometric comparison libraries. The native proof uses earlier AbPh Fourier compatibility, operator, and Fredholm modules. The Comparator factors the shared model into `C181VenueCommonModel.lean` and preserves the shared mathematical definitions and target signatures in `Challenge.lean`.

The three files in `src/C181ThirdParty/Ho` adapt Jonathan Ho’s Apache-2.0 Lean formalization with a separate namespace and Lean 4.36.0 module headers. The original project is pinned below. [Upstream formalization](https://github.com/hojonathanho/isoperimetric/tree/29768f8beeaf17295cdf3853d37da35d7e2b0a5f)

`src/C181Broader/Eq10PhysicalAutocorrelation.lean` retains Moritz Doll’s upstream copyright and author credit. Its source distinguishes the Mathlib autocorrelation construction from the added physical coefficient readback.
