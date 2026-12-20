import Other01

/-! Statements and axiom reports for the main results. Run `lake env lean CheckAll.lean`. -/

-- Theorem 1.2 (exact rectangular diameter)
#check @Miura.diam_flipGraph
#print axioms Miura.diam_flipGraph
-- Theorem 5.2 (diameter equals D(m, n)) and connectivity
#check @Miura.diam_flipGraph_eq_Dmn
#print axioms Miura.diam_flipGraph_eq_Dmn
#check @Miura.flipGraph_connected
#print axioms Miura.flipGraph_connected
-- Theorem 1.1 (slowest-chain conjecture) and its sharpness
#check @Miura.slowest_chain
#print axioms Miura.slowest_chain
#check @Miura.slowest_chain_sharp
#print axioms Miura.slowest_chain_sharp
-- Corollary 5.1 (dispersion of 1-Lipschitz functions)
#check @Miura.disp_le_Dmn
#print axioms Miura.disp_le_Dmn
-- Proposition 5.3 (closed form for D)
#check @Miura.Dmn_closed_form
#print axioms Miura.Dmn_closed_form
-- Gupta's distance formula (flip distance = median dispersion of (f - g)/2)
#check @Miura.edist_flipGraph
#print axioms Miura.edist_flipGraph
-- Proposition 3.3 extended to all sets (vertex isoperimetry by compression)
#check @Miura.iso
#print axioms Miura.iso
-- Proposition 4.2 (step price) and Lemma 4.1 (rank price)
#check @Miura.step_price
#print axioms Miura.step_price
#check @Miura.Lam_top
#print axioms Miura.Lam_top
-- Equation (1) (level-crossing identity)
#check @Miura.disp_eq_levelSum
#print axioms Miura.disp_eq_levelSum
