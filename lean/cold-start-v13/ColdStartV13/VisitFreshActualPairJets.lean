import ColdStartV13.VisitFreshLiteralPair
import ColdStartV13.VisitFreshChartPrices
namespace ColdStartV13.VisitFreshActualPairJets
open Set MeasureTheory Real Finset
open ColdStartV13.VisitFreshLiteralPair ColdStartV13.VisitFreshChartPrices
open ColdStartV13.VisitLocalAugmentedReadoutJets ColdStartV13.VisitFreshPhysicalTriple
open ColdStartV13.VisitFreshLocalRows ColdStartV13.VisitGrid ColdStartV13.VisitShift
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds ColdStartV13.GaussianSobolev
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.VisitFreshSlopeBudget
open scoped ContDiff
noncomputable section
variable {r : ℝ}
theorem schedule_correction_small {q : ℝ} {B : ℕ} (hq : 0<q) (hQ : q≤1/2) (hB : 90≤B) :
    3*(14680064*(q⁻¹)^9*q^B)≤1/2 := by
  have he : q^B = q^(B-9)*q^9 := by rw [←pow_add];congr 1;omega
  calc
    _ = 44040192*q^(B-9) := by rw [he];field_simp;ring
    _ ≤ 44040192*(1/2:ℝ)^30 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (pow_le_pow_of_le_one hq.le (by linarith) (show 30≤B-9 by omega)).trans
        (pow_le_pow_left₀ hq.le hQ _)
    _ ≤ _ := by norm_num

theorem actual_pair_prices {B K s d : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x) (u : Times) (z : Triple (Fin d)) :
    let q := Precision.q B K
    let a := Precision.a B K
    let F := posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let φ := fun y : Triple (Fin d)=>correction F hr hr1 u y.1 y.2
    let ψ := fun y : Triple (Fin d)=>y.2+φ y
    let J := fderiv ℝ (fun v=>ψ (z.1,v)) z.2
    let C := 14680064*q⁻¹^9*a
    ContDiff ℝ ω ψ ∧ ‖fderiv ℝ φ z‖≤1/2 ∧ ‖fderiv ℝ ψ z‖≤3/2 ∧
      0<J.det ∧ ‖Ring.inverse J‖≤2 ∧
      ‖fderiv ℝ (fderiv ℝ ψ) z‖≤18*C*r⁻¹ ∧ ‖iteratedFDeriv ℝ 3 ψ z‖≤162*C*(r⁻¹)^2 := by
  intro q a F φ ψ J C
  let g := scaledCorrection F hr hr1 u (0 : V (Fin d))
  let P := unscale (X:=V (Fin d)) (E:=V (Fin d)×V (Fin d)) r
  have he : φ = g ∘ P := by
    funext y
    change correction F hr hr1 u y.1 y.2 =
      correction F hr hr1 u (0+r • (r⁻¹ • y.1)) y.2
    rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul,zero_add]
  have hjet (n : ℕ) (hn : 0<n) (hn3 : n≤3) :=
    scheduled_scaled_pair_derivatives hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode 0 u (P z) hn hn3
  have hg : ContDiff ℝ ω g := (hjet 1 (by decide) (by decide)).1
  have hφ : ContDiff ℝ ω φ := he ▸ hg.comp P.contDiff
  have hcap (n : ℕ) (hn : 0<n) (hn3 : n≤3) : ‖iteratedFDeriv ℝ n φ z‖≤
      n.factorial*(C*r)*(3:ℝ)^n*(r⁻¹)^n := by
    rw [he]
    exact unscale_jet hr hr1 g hg z n _ (hjet n hn hn3).2
  have hc₁ : ‖fderiv ℝ φ z‖≤1/2 := by
    rw [←norm_iteratedFDeriv_one φ]
    apply (hcap 1 (by decide) (by decide)).trans
    have hh := scheduled_row_inputs hB hK hdy hCut
    have h := schedule_correction_small hh.2.1 hh.2.2.1 hB
    apply le_trans _ h
    dsimp only [C,q,a,Precision.a]
    rw [Nat.factorial_one,Nat.cast_one,one_mul,pow_one,pow_one]
    field_simp; ring_nf; exact le_rfl
  have hp := forward_prices φ (hφ.of_le (by simp : (3:ℕ∞ω)≤ω)) z
  have hp' := det_and_inverse (tape_fderiv_budget φ (hφ.differentiable (by simp)) z (1/2) hc₁)
  refine ⟨contDiff_snd.add hφ,hc₁,hp.1.trans (by linarith),hp'.1,hp'.2,?_,?_⟩
  · rw [hp.2.1]
    apply (hcap 2 (by decide) (by decide)).trans_eq
    norm_num;field_simp;ring
  · rw [hp.2.2]
    apply (hcap 3 (by decide) (by decide)).trans_eq
    norm_num;field_simp;ring
#print axioms actual_pair_prices
end
end ColdStartV13.VisitFreshActualPairJets
