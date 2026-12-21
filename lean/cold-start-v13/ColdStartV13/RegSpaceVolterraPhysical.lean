import ColdStartV13.RegSpaceVolterraEuclidean
import ColdStartV13.ImplicitRowContinuumScale

/-!
# Physical positive-width posterior Volterra row in Appendix A

For the H=aI reference used by the Gaussian Sobolev argument,
the genuine continuum equation has the exact physical
aL·(8b)^k·h^(1−k) coefficient cap.
-/

namespace ColdStartV13.RegSpaceVolterraPhysical

open Set MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.GibbsCurvature ColdStartV13.ImplicitRowTaylor
open ColdStartV13.ImplicitRowLeastBudget ColdStartV13.ImplicitRowFiniteRecurrence
open ColdStartV13.ImplicitRowPhysicalScale ColdStartV13.ImplicitRowContinuumScale
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowPathOrderTerms
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.RegSpaceVolterraEuclidean
open scoped ContDiff

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def normalizePath (x : V ι) (h b : ℝ) (Y : V ι→C(UnitInterval,V ι)) (y : V ι) :
    C(UnitInterval,V ι) :=
  h⁻¹ • Y (x+(h/b)•y)

omit [DecidableEq ι] in
theorem normalizePath_contDiff (x : V ι) (h b : ℝ) (Y : V ι→C(UnitInterval,V ι))
    (hY : ContDiff ℝ ω Y) : ContDiff ℝ ω (normalizePath x h b Y) := by
  have hu : ContDiff ℝ ω (fun y : V ι=>x+(h/b)•y) := by fun_prop
  exact (hY.comp hu).const_smul _

omit [DecidableEq ι] in
theorem normalizePath_family (x : V ι) (h b : ℝ) (Y : V ι→C(UnitInterval,V ι)) :
    extendFamily (normalizePath x h b Y) = unitRows (extendFamily Y) x h b := rfl

set_option maxHeartbeats 1200000 in
/-- Exact physical continuum row bound for the actual posterior
force under the isotropic H=aI reference. As in the manuscript,
the derivative is at a genuine smooth solution of the original
signed integral equation. -/
theorem actual_posterior_volterra_physical_rows {U : V ι→ℝ} {κ : ℝ} {a : NNReal} {h b : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hh : 0<h) (hb : 0<b)
    (hsc : StrongConvexOn Set.univ κ⁻¹ U) (hdU : Differentiable ℝ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x)
    (r : C(UnitInterval,ℝ)) (hr : ∀ t,h≤r t) (hr1 : ∀ t,r t≤1)
    (A : ℝ→ℝ) (hA : IntegrableOn A (Icc 0 1) volume)
    (Y d Q : V ι→C(UnitInterval,V ι))
    (hY : ContDiff ℝ ω Y) (hd : ContDiff ℝ ω d) (hQ : ContDiff ℝ ω Q)
    (hEq : ∀ y,Y y-d y=prefixCLM A hA (Q y))
    (hFQ : ∀ y t,extendFamily Q y t=posteriorForce (scaledPotential U a)
      (extend r t) (extendFamily Y y t))
    (D : ℝ→V ι→L[ℝ]V ι) (z : ℝ→V ι) (hD : ∀ t,‖D t‖≤b)
    (hAff : ∀ y t,extendFamily d y t=D t y+z t)
    (x : V ι) {L : ℝ} (hL : 0≤L) (hα : (a:ℝ)*L≤1/8)
    (hMass : (∫ s in Icc (0:ℝ) 1,|A s|)≤L)
    {k : ℕ} (hk' : 0<k) :
    ((a:ℝ)*L)*(8*b)^k*h/h^k ∈ budgetSet
      (rowTensor (extendFamily Y) (extendFamily d) x k) (fun _ w=>Real.sqrt (energy w)) := by
  let Yn := normalizePath x h b Y
  let dn := normalizePath x h b d
  let Qn := normalizePath x h b Q
  let Dn := fun t : ℝ => b⁻¹ • D t
  let zn := fun t : ℝ => h⁻¹ • (D t x+z t)
  have hYn : ContDiff ℝ ω Yn := normalizePath_contDiff x h b Y hY
  have hdn : ContDiff ℝ ω dn := normalizePath_contDiff x h b d hd
  have hQn : ContDiff ℝ ω Qn := normalizePath_contDiff x h b Q hQ
  have hEqn (y : V ι) : Yn y-dn y=prefixCLM A hA (Qn y) := by
    change h⁻¹ • Y (x+(h/b)•y)-h⁻¹ • d (x+(h/b)•y) =
      prefixCLM A hA (h⁻¹ • Q (x+(h/b)•y))
    let w := x+(h/b)•y
    have he := congrArg (fun v : C(UnitInterval,V ι)=>h⁻¹ • v) (hEq w)
    calc
      _ = h⁻¹ • (Y w-d w) := (smul_sub h⁻¹ (Y w) (d w)).symm
      _ = h⁻¹ • prefixCLM A hA (Q w) := he
      _ = _ := ((prefixCLM A hA).map_smul h⁻¹ (Q w)).symm
  have hFQn (y : V ι) (t : ℝ) :
      extendFamily Qn y t=normalizedPathForce U a h r t (extendFamily Yn y t) := by
    change h⁻¹ • extendFamily Q (x+(h/b)•y) t =
      h⁻¹ • posteriorForce (scaledPotential U a) (extend r t)
        (h • (h⁻¹ • extendFamily Y (x+(h/b)•y) t))
    rw [smul_smul,mul_inv_cancel₀ hh.ne',one_smul,hFQ]
  have hDn (t : ℝ) : ‖Dn t‖≤1 := by
    change ‖b⁻¹ • D t‖≤1
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hb.le)]
    calc
      _ ≤ b⁻¹*b := mul_le_mul_of_nonneg_left (hD t) (inv_nonneg.mpr hb.le)
      _ = 1 := inv_mul_cancel₀ hb.ne'
  have hAffn (y : V ι) (t : ℝ) : extendFamily dn y t=Dn t y+zn t := by
    change h⁻¹ • extendFamily d (x+(h/b)•y) t =
      b⁻¹ • D t y+h⁻¹ • (D t x+z t)
    have he : h⁻¹*(h/b)=b⁻¹ := by field_simp
    rw [hAff,map_add,map_smul]
    rw [show D t x+(h/b) • D t y+z t = (h/b) • D t y+(D t x+z t) by abel,
      smul_add,smul_smul,he]
  have hUnit := normalized_actual_posterior_volterra_rows hk ha hh hsc hdU hLip x₀ hmode
    r hr hr1 A hA Yn dn Qn hYn hdn hQn hEqn hFQn Dn zn hDn hAffn 0 hL hα hMass hk'
  exact physical_continuum_row_budget_of_unit (extendFamily Y) (extendFamily d) x hh hb
    (extendFamily_contDiff Y hY) (extendFamily_contDiff d hd) _ k hUnit

end
end ColdStartV13.RegSpaceVolterraPhysical
