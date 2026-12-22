import CliffordMarcusOliveira

-- Clifford
#print axioms CliffordMarcusOliveira.bit
#print axioms CliffordMarcusOliveira.toggle_twice
#print axioms CliffordMarcusOliveira.toggle_comm
#print axioms CliffordMarcusOliveira.phase_toggle
#print axioms CliffordMarcusOliveira.phase_sq
#print axioms CliffordMarcusOliveira.gen_transpose
#print axioms CliffordMarcusOliveira.gen_sq
#print axioms CliffordMarcusOliveira.gen_skew
#print axioms CliffordMarcusOliveira.gamma_transpose
#print axioms CliffordMarcusOliveira.gamma_unit
#print axioms CliffordMarcusOliveira.gamma_gen
#print axioms CliffordMarcusOliveira.gamma_rel
#print axioms CliffordMarcusOliveira.gamma_sq

-- Words
#print axioms CliffordMarcusOliveira.rest_inj
#print axioms CliffordMarcusOliveira.bits_step
#print axioms CliffordMarcusOliveira.head_new
#print axioms CliffordMarcusOliveira.word_orth
#print axioms CliffordMarcusOliveira.gen_word_disjoint
#print axioms CliffordMarcusOliveira.word_cross
#print axioms CliffordMarcusOliveira.word_reverse
#print axioms CliffordMarcusOliveira.B_adjoint_eq
#print axioms CliffordMarcusOliveira.B_involution
#print axioms CliffordMarcusOliveira.B_skew

-- Pin
#print axioms CliffordMarcusOliveira.Orth.other
#print axioms CliffordMarcusOliveira.Orth.det_sq
#print axioms CliffordMarcusOliveira.house_act
#print axioms CliffordMarcusOliveira.house_sq
#print axioms CliffordMarcusOliveira.house_det
#print axioms CliffordMarcusOliveira.reflect_gamma
#print axioms CliffordMarcusOliveira.Pin.ortho
#print axioms CliffordMarcusOliveira.pin_lift
#print axioms CliffordMarcusOliveira.Covers.row

-- Minor
#print axioms CliffordMarcusOliveira.contract
#print axioms CliffordMarcusOliveira.minor_identity

-- Bessel
#print axioms CliffordMarcusOliveira.ip_comm
#print axioms CliffordMarcusOliveira.ip_nonneg
#print axioms CliffordMarcusOliveira.ip_pin
#print axioms CliffordMarcusOliveira.B_symmetric
#print axioms CliffordMarcusOliveira.B_orthonormal
#print axioms CliffordMarcusOliveira.bessel
#print axioms CliffordMarcusOliveira.odd_minor

-- Regular
#print axioms CliffordMarcusOliveira.gen_mem
#print axioms CliffordMarcusOliveira.gamma_mem
#print axioms CliffordMarcusOliveira.Pin.mem
#print axioms CliffordMarcusOliveira.word_mem
#print axioms CliffordMarcusOliveira.B_mem
#print axioms CliffordMarcusOliveira.trace_coordinates
#print axioms CliffordMarcusOliveira.coord_bijective
#print axioms CliffordMarcusOliveira.mask_count

-- Transfer
#print axioms CliffordMarcusOliveira.Unitary.other
#print axioms CliffordMarcusOliveira.mask_det
#print axioms CliffordMarcusOliveira.leib_sum
#print axioms CliffordMarcusOliveira.weight_mass
#print axioms CliffordMarcusOliveira.signed_transfer

-- Patterns
#print axioms CliffordMarcusOliveira.cycle_odd
#print axioms CliffordMarcusOliveira.triple_odd
#print axioms CliffordMarcusOliveira.zero_list_exact
#print axioms CliffordMarcusOliveira.zero_list_unique
#print axioms CliffordMarcusOliveira.W_real
#print axioms CliffordMarcusOliveira.T6_real

-- Curve
#print axioms CliffordMarcusOliveira.paley_unitary
#print axioms CliffordMarcusOliveira.paley_minor
#print axioms CliffordMarcusOliveira.curve_unitary
#print axioms CliffordMarcusOliveira.curve_value
#print axioms CliffordMarcusOliveira.witness_unitary
#print axioms CliffordMarcusOliveira.witness_value

-- Padding
#print axioms CliffordMarcusOliveira.W_embedded
#print axioms CliffordMarcusOliveira.pad_unitary
#print axioms CliffordMarcusOliveira.pad_in
#print axioms CliffordMarcusOliveira.pad_right
#print axioms CliffordMarcusOliveira.pad_left
#print axioms CliffordMarcusOliveira.pad_minor
#print axioms CliffordMarcusOliveira.witness_outside
#print axioms CliffordMarcusOliveira.eriksson_61

-- Census
#print axioms CliffordMarcusOliveira.census_sum
#print axioms CliffordMarcusOliveira.cell00
#print axioms CliffordMarcusOliveira.cell01
#print axioms CliffordMarcusOliveira.cell02
#print axioms CliffordMarcusOliveira.cell03
#print axioms CliffordMarcusOliveira.cell04
#print axioms CliffordMarcusOliveira.cell10
#print axioms CliffordMarcusOliveira.cell11
#print axioms CliffordMarcusOliveira.cell12
#print axioms CliffordMarcusOliveira.cell13
#print axioms CliffordMarcusOliveira.cell14
#print axioms CliffordMarcusOliveira.cell20
#print axioms CliffordMarcusOliveira.cell21
#print axioms CliffordMarcusOliveira.cell22
#print axioms CliffordMarcusOliveira.cell23
#print axioms CliffordMarcusOliveira.cell24
#print axioms CliffordMarcusOliveira.cell30
#print axioms CliffordMarcusOliveira.cell31
#print axioms CliffordMarcusOliveira.cell32
#print axioms CliffordMarcusOliveira.cell33
#print axioms CliffordMarcusOliveira.cell34
#print axioms CliffordMarcusOliveira.cell40
#print axioms CliffordMarcusOliveira.cell41
#print axioms CliffordMarcusOliveira.cell42
#print axioms CliffordMarcusOliveira.cell43
#print axioms CliffordMarcusOliveira.cell44
#print axioms CliffordMarcusOliveira.cell50
#print axioms CliffordMarcusOliveira.cell51
#print axioms CliffordMarcusOliveira.cell52
#print axioms CliffordMarcusOliveira.cell53
#print axioms CliffordMarcusOliveira.cell54

-- Identity
#print axioms CliffordMarcusOliveira.census_value
#print axioms CliffordMarcusOliveira.pair_counts
#print axioms CliffordMarcusOliveira.perm_identity
#print axioms CliffordMarcusOliveira.tao_identity
#print axioms CliffordMarcusOliveira.T6_bound

-- Floor
#print axioms CliffordMarcusOliveira.complexify_unitary
#print axioms CliffordMarcusOliveira.real_minor
#print axioms CliffordMarcusOliveira.F_floor
#print axioms CliffordMarcusOliveira.perm_orth
#print axioms CliffordMarcusOliveira.F_attain
#print axioms CliffordMarcusOliveira.real_minimum

-- Tao
#print axioms CliffordMarcusOliveira.zeta_sum
#print axioms CliffordMarcusOliveira.zeta_cube
#print axioms CliffordMarcusOliveira.zeta_star
#print axioms CliffordMarcusOliveira.tao_unitary
#print axioms CliffordMarcusOliveira.tao_zero
#print axioms CliffordMarcusOliveira.tao_F
#print axioms CliffordMarcusOliveira.tao_T6

-- Matching
#print axioms CliffordMarcusOliveira.row_mass
#print axioms CliffordMarcusOliveira.col_mass
#print axioms CliffordMarcusOliveira.entry_bound
#print axioms CliffordMarcusOliveira.heavy_matching

-- Corner
#print axioms CliffordMarcusOliveira.corner_in
#print axioms CliffordMarcusOliveira.corner_row
#print axioms CliffordMarcusOliveira.corner_col
#print axioms CliffordMarcusOliveira.corner_last
#print axioms CliffordMarcusOliveira.T6_corner

-- Path
#print axioms CliffordMarcusOliveira.path_ok
#print axioms CliffordMarcusOliveira.listed_rect
#print axioms CliffordMarcusOliveira.diagonal_slot
#print axioms CliffordMarcusOliveira.path_slot

-- Bound
#print axioms CliffordMarcusOliveira.corner_gap
#print axioms CliffordMarcusOliveira.W_upper
#print axioms CliffordMarcusOliveira.W_maximum

-- Root
#print axioms CliffordMarcusOliveira.hits_iff_image
#print axioms CliffordMarcusOliveira.coordinate_minor
#print axioms CliffordMarcusOliveira.T6_maximum

