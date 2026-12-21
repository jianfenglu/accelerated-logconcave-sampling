import ColdStartV13.StandardAxiomAudit
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace ColdStartV13.V0903SeedAssembleTariff
/-- Finitely specified linear polynomials in L and in the proved
q-only clock envelope, to harmonize the exact seed bill with the
positive-history terminal statement. -/
noncomputable def coef (L:ℝ) : ℝ := 65536+(33/2)*(12*L+6000)*131072
noncomputable def clock (Q:ℝ) : ℝ := (33/2)*Q

theorem actual {R G L a ε I Q N:ℝ} (r:0≤R)(g:0≤G)(l:0≤L)(i:0≤I)(q:0≤Q)
    (h: -((65536-33/2)*G+(33/2)*(12*L+6000)*131072*R+
      (33/2)*Q*Real.sqrt a*ε^2)≤N) :
    -(coef L*(R+G+ε^2))-clock Q*Real.sqrt a*(I+ε^2)≤N :=by
  let B:ℝ := (33/2)*(12*L+6000)*131072
  have b:0≤B:=by dsimp[B];positivity
  have q':0≤clock Q*Real.sqrt a:=mul_nonneg (mul_nonneg (by norm_num) q) (Real.sqrt_nonneg _)
  change -((65536-33/2)*G+B*R+clock Q*Real.sqrt a*ε^2)≤N at h
  change -((65536+B)*(R+G+ε^2))-clock Q*Real.sqrt a*(I+ε^2)≤N
  nlinarith only [h,mul_nonneg b g,mul_nonneg b (sq_nonneg ε),mul_nonneg q' i,r,g,sq_nonneg ε]
end ColdStartV13.V0903SeedAssembleTariff
#assert_standard_axioms ColdStartV13.V0903SeedAssembleTariff.actual
#print axioms ColdStartV13.V0903SeedAssembleTariff.actual
