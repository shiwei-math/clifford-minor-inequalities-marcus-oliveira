# Clifford minor inequalities: Lean certificate

Import `CliffordMarcusOliveira`. All theorem names below are in that namespace.
Lean 4.34.1 and Mathlib v4.34.1 are pinned. The proofs use no external
arithmetic certificates, numerical approximations, or solver output.

## Results and entry points

| Status | Statement | Lean entry points |
| --- | --- | --- |
| COMPLETE PROOF | For any finite family of equal-row/column-size slots (sizes may vary), if the sum of the two intersection sizes is odd for each distinct pair, the sum of squared real minors is at most one, in every dimension. | `odd_minor`, `coordinate_minor` |
| COUNTEREXAMPLE | Eriksson 6.1 and the real lifting question of Petkov Remark 6.1(ii): one complex unitary in each dimension n >= 5 has full minor data outside the convex hull of real orthogonal data. | `witness_outside`, `eriksson_61` |
| COMPLETE PROOF | Eriksson 6.2 in the 45-term price formulation: the minimum of F on real orthogonal matrices of order six is one. | `real_minimum`, `F_attain` |
| COMPLETE PROOF | On U(6), F + 4 T6 = 5 and the maximum of T6 is 5/4, attained by Tao's matrix. | `tao_identity`, `T6_maximum` |
| COMPLETE PROOF | The maximum of W on U(5) exists and lies in [27/25, 5/4 - 1/648]. | `W_maximum` |

### Conventions

- `Sq n K` is a square matrix indexed by `Fin n` (starting at 0).
  `Orth O` means transpose(O) O = I; `Unitary U` means U U* = I.
- A `Slot n` of size k is two injective maps from `Fin k` to `Fin n`.
  `bits` takes the image set. Reordering changes at most the determinant sign.
  `m U s` is the squared complex modulus of the submatrix determinant;
  `rMinor O s` is the square of the real determinant. The convex hull lives
  in the real vector space of functions on **all** slots, including all orders.
- On the cyclic five labels, L(i) = [i-1,i+1], R(i) = [i-2,i+2].
  W sums the five events L(i):R(i). On six labels, + appends 5.
  T6 sums L(i)+:R(i)+ and R(i)+:[R(i),i], with no normalization.
  F sums the 45 increasing pair rectangles ij:ab with
  e(ia)+e(jb) = e(ib)+e(ja) modulo 3. The exponent e is [0,1,2,2,1]
  at differences 0,...,4 modulo 5 and zero on row or column 5.
- A permutation sends rows to columns. The signed weight at p is the
  real part of sign(p) times the product of U[i,p(i)] times conjugate(det U).
  Nonnegativity of these weights is neither assumed nor concluded.

## Theorem map

Each row names a source module and all the declarations carrying that step.
Private proof helpers are grouped at the end. The 30 cells use zero-based
indices: `cell00` through `cell54` mean exactly `cellAB` for A = 0,...,5
and B = 0,...,4.

### Concrete real Clifford algebra and the all-order bound

| Module | Theorems | Mathematical statement |
| --- | --- | --- |
| Clifford | `bit`, `toggle_twice`, `toggle_comm` | Symmetric difference with a singleton flips one bit, is involutive, and commutes with other flips. |
| Clifford | `phase_toggle`, `phase_sq` | The sign counts occupied smaller indices. Flipping j changes the i-sign exactly for j < i; its square is one. |
| Clifford | `gen_transpose`, `gen_sq`, `gen_skew` | The signed flips are symmetric, square to I and anticommute at distinct indices. |
| Clifford | `gamma_transpose`, `gamma_unit`, `gamma_gen`, `gamma_rel`, `gamma_sq` | Linear combinations give symmetric vector multiplication. Coordinate vectors give the generators; the anticommutator is twice the dot product times I, and unit vectors square to I. |
| Words | `rest_inj`, `bits_step`, `head_new` | Deleting the first entry preserves injectivity and splits off one new bit. |
| Words | `word_orth`, `gen_word_disjoint`, `word_cross`, `word_reverse` | Words are orthogonal. Passing a disjoint letter costs (-1)^k. Two words cross with sign (-1)^(kl + intersection size); reversal uses the same size-dependent sign for both sides of a slot. |
| Words | `B_adjoint_eq`, `B_involution`, `B_skew` | B(X) = word(I) X transpose(word(J)) equals its adjoint action, squares to the identity, and anticommutes for odd total intersection. |
| Regular | `gen_mem`, `gamma_mem`, `Pin.mem`, `word_mem`, `B_mem` | The generated real subalgebra contains generators, vectors, Pin products and words, and is preserved by B. |
| Regular | `mask_count`, `coord_bijective`, `trace_coordinates` | There are 2^n masks. Taking the empty-mask column identifies the generated subalgebra bijectively with all real mask vectors. Normalized Frobenius pairing is exactly their dot product. |
| Pin | `Orth.other`, `Orth.det_sq` | Both inverse identities hold and det(O)^2 = 1. |
| Pin | `house_act`, `house_sq`, `house_det`, `reflect_gamma` | A unit normal gives v -> v - 2(u.v)u, an involution of determinant -1. Its Clifford implementation carries this determinant twist. |
| Pin | `Pin.ortho`, `pin_lift`, `Covers.row` | Pin products are orthogonal. Every O has a Pin lift q satisfying gamma(Ov) q = det(O) q gamma(v); the row version moves a generator past q. |
| Minor | `contract`, `minor_identity` | Moving a vector through a reversed nonempty word yields the alternating deletion sum plus the graded remainder. Consequently ip(q,B(q)) = det(O)^k det O[I,J] for every covered O and every size, including zero. |
| Bessel | `ip_comm`, `ip_nonneg`, `ip_pin` | The normalized trace pairing is symmetric, nonnegative on squares and gives Pin products unit length. |
| Bessel | `B_symmetric`, `B_orthonormal`, `bessel`, `odd_minor` | Self-adjointness and anticommutation give an orthonormal family B(s)q. Expanding the squared projection residual proves Bessel and the real minor bound. |
| Root | `coordinate_minor` | For each O one unit Pin lift simultaneously gives the signed determinant formula in ordinary mask coordinates for every slot. |

Here `Cl n` is the ambient matrix ring acting on masks. The Clifford algebra
is `regular n`, not the full ring. The determinant proof uses Clifford
contraction and Laplace expansion to compute the determinant.

### Signed transfer, the five-cycle separator, and the six-point tests

| Module | Theorems | Mathematical statement |
| --- | --- | --- |
| Transfer | `Unitary.other`, `mask_det` | The other inverse identity holds. Zeroing the entries from I to the complement of J gives a determinant whose product with conjugate(det U) is m(U,s). |
| Transfer | `leib_sum`, `weight_mass`, `signed_transfer` | The row-to-column Leibniz sum gives det U. The signed table has total mass one and exactly reproduces every minor probability, in any size. |
| Root | `hits_iff_image` | The incidence predicate is exactly p(I) = J. |
| Patterns | `cycle_odd`, `triple_odd`, `W_real`, `T6_real` | The five slots have pairwise total intersection one; the ten triples have total intersection three for all distinct pairs. Both real sums are at most one. |
| Patterns | `zero_list_exact`, `zero_list_unique` | The 45 slots cover precisely the increasing rectangles satisfying the Tao phase equality, without repetition. |
| Curve | `paley_unitary`, `paley_minor` | The circulant with diagonal 1-4x and off-diagonal x + iy chi(i-j) is unitary if 5x^2 + y^2 = 2x. Each distinguished squared minor is 16x^2 y^2. |
| Curve | `curve_unitary`, `curve_value`, `witness_unitary`, `witness_value` | With x = 2/(5+r^2), y = rx, all real r give unitaries and W = 1280 r^2/(5+r^2)^4. At r = sqrt(5/3) the value is 27/25. |
| Padding | `W_embedded` | In any order n >= 5, the five upper-left minor events sum to at most one for every real orthogonal matrix, without a block hypothesis. |
| Padding | `pad_unitary`, `pad_in`, `pad_right`, `pad_left`, `pad_minor` | Identity padding in the original finite index type is unitary, agrees on the old block, has identity rows and columns outside it, and preserves every old minor probability. |
| Padding | `witness_outside`, `eriksson_61` | A separating half-space excludes the five-dimensional witness and every identity padding from the respective real minor convex hull. |
| Census | `census_sum`, `cell00` through `cell54` | Deleting successive first images enumerates permutations bijectively. Each cell evaluates the 24 remaining permutations for fixed first two digits; scores 1 and 721 encode (F,T6) = (1,1) and (5,0), and all other outcomes score zero. |
| Identity | `census_value`, `pair_counts`, `perm_identity` | The score sum is 259920. Base 721 and the cardinality 720 give exactly 360 of each type, hence F(p) + 4 T6(p) = 5 for all permutations. |
| Identity | `tao_identity`, `T6_bound` | Signed transfer gives F + 4 T6 = 5 on every unitary of order six. Nonnegativity of F gives T6 <= 5/4. |
| Floor | `complexify_unitary`, `real_minor` | Viewing real orthogonals over the complex numbers preserves unitarity and squared minors. |
| Floor | `F_floor`, `perm_orth`, `F_attain`, `real_minimum` | The real floor is one; the permutation [0,2,4,1,3,5] attains it. |
| Tao | `zeta_sum`, `zeta_cube`, `zeta_star` | zeta = (-1 + i sqrt(3))/2 satisfies 1+zeta+zeta^2 = 0, has cube one and conjugate zeta^2. |
| Tao | `tao_unitary`, `tao_zero`, `tao_F`, `tao_T6` | Entries zeta^e/sqrt(6) give a unitary matrix; each designated minor vanishes, F = 0 and T6 = 5/4. |
| Root | `T6_maximum` | The unitary T6 values have greatest element 5/4. |

The signed-transfer proof groups the row-masked Leibniz terms and compresses
the product with the adjoint to the selected Gram matrix using
det(I+AB) = det(I+BA). This proves the needed complementary-minor transfer
directly, without assuming a general Cauchy-Binet formula.

### The strict bound at five

| Module | Theorems | Mathematical statement |
| --- | --- | --- |
| Matching | `row_mass`, `col_mass`, `entry_bound`, `heavy_matching` | Squared moduli sum to one in every row and column. Each is at most one. Hall's theorem gives a perfect matching at threshold 1/9 in order five. |
| Corner | `corner_in`, `corner_row`, `corner_col`, `corner_last`, `T6_corner` | In V direct sum 1 the added row and column vanish off the last diagonal entry. T6 reduces exactly to W(V). |
| Path | `path_ok`, `listed_rect`, `diagonal_slot`, `path_slot` | Every permutation of five labels has a fixed point or a successive two-step path whose sorted rectangle occurs in F. F contains the diagonal entry cost and, in the path case, a distinct determinant cost. |
| Bound | `corner_gap`, `W_upper`, `W_maximum` | For V unitary of order five, F(V direct sum 1) >= 1/162. The six-point identity gives W <= 5/4 - 1/648; compactness, continuity and the witness give the attained maximum and the two-sided interval. |

### Private proof steps

| Module | Helpers | Statement used internally |
| --- | --- | --- |
| Clifford, Words | `gen_mul`, `gen_word`, `inter_step` | Multiply signed flips, move a letter through a word including a repeated bit, and update the intersection count at the head. |
| Pin | `isom`, `gamma_lin`, `lift_step`, `align`, `lift_aux` | Orthogonals preserve dot products; vector multiplication is linear in a reflection update. Align two distinct unit vectors while fixing their common perpendicular directions, composing the lifts by induction over the unfixed labels. |
| Minor | `omit_succ`, `omit_zero`, `amp_pull`, `amp_contract`, `amp_det` | Deletion recursion, cyclic trace transport, the resulting Laplace recurrence, and its determinant solution before trace normalization. |
| Regular | `backSign_toggle`, `backSign_sq`, `right_sym`, `right_comm`, `commutes`, `flip_insert`, `constant_diag`, `col_dot`, `unit_coord` | Right flips have the corresponding trailing signs and commute with left multiplication. Diagonals of commuting matrices are constant. This identifies column pairings and produces every single-mask coordinate. |
| Transfer | `det_support`, `mask_leib` | Compress a matrix equal to the identity outside selected rows; a masked Leibniz term is the original term exactly on the incidence event and zero otherwise. |
| Curve, Padding | `correlation`, `overlap_re`, `incl_iso`, `separate` | Evaluate cyclic correlations, preserve overlap under embeddings, verify the coordinate inclusion is isometric, and extend the price inequality to the convex hull. |
| Identity | `table_ok`, `survey`, `six_card`, `decode` | Assemble the cells, split the permutation sum into blocks, count 720 permutations and decode the two classes with no exceptions. |
| Tao | `counts`, `ortho_sum` | For distinct rows each difference residue occurs twice; the character sum is zero off the diagonal and six on it. |
| Matching | `rectangle` | If s rows have t neighbors with t < s, the outside mass is at least s-t, incompatible with the strict entry threshold and s(5-t) <= 9(s-t). |
| Corner, Path | `first_half`, `second_half`, `path_cases`, `unroll`, `rect_swap` | The first five triples reduce to pairs, the others vanish; check all Lehmer digits of a five-permutation and preserve squared determinants under sorting. |
| Bound | `two_costs`, `compact_unitary` | The two matching costs total at least 1/162 by a completed square. Order-five unitaries form a closed subset of the compact entrywise unit ball. |

## Boundary and replay

**OPEN:** The exact maximum of W on U(5) is not determined by the interval.
This certificate takes the strict-upper-bound alternative. The orbit-3 and
orbit-5 inequalities, the 320 versus 256 incidence example and its spectral
padding, and the unrestricted Marcus-de Oliveira conjecture are outside its
scope. For 6.2 the formal statement is the price minimum, not a separate
proof of a representation-theoretic equivalence to a projection formulation.

From the package root in PowerShell:

```powershell
$env:LEAN_NUM_THREADS = '4'
lake exe cache get
lake build
lake env lean CheckAxioms.lean
lake env leanchecker --fresh CliffordMarcusOliveira
```

There are 18 focused modules and one root module, with 142 public theorem
declarations (including 30 finite census cells) and 42 private helpers.
`CheckAxioms.lean` lists each public theorem explicitly. The permitted
foundational dependencies are `propext`, `Classical.choice`, and `Quot.sound`.
The finite checks use kernel reduction. The source inventory excludes Lake's
generated dependency and build directory `.lake/`.
