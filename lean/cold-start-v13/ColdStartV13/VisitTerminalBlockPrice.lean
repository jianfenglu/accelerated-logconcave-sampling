import ColdStartV13.VisitTerminalTreePrice
import ColdStartV13.VisitFreshActualPairJets
import ColdStartV13.VisitScaledInitialStack
namespace ColdStartV13.VisitTerminalBlockPrice
open Set
open ColdStartV13.VisitFreshRootHigher ColdStartV13.VisitFreshLiteralPair ColdStartV13.VisitFreshChartPrices
open ColdStartV13.VisitFreshActualPairJets ColdStartV13.VisitFreshThirdCalculus ColdStartV13.VisitFreshPhysicalTriple
open ColdStartV13.VisitScaledInitialStack ColdStartV13.VisitFreshLocalRows ColdStartV13.VisitFreshPhysicalSplit
open ColdStartV13.GaussianSobolev ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.GibbsCurvature ColdStartV13.ScheduledComparisonLaw
open scoped ContDiff NNReal
noncomputable section
set_option maxHeartbeats 1200000
def size (A K:ℕ) : ℝ := 3*14680064*(Precision.q A K)⁻¹^9*Precision.a A K
theorem size_pos {A K:ℕ} (hK:16≤K) : 0<size A K := by
  have hq := Precision.q_pos (A:=A) (K:=K) (by omega)
  have ha := Precision.a_pos (A:=A) (K:=K) (by omega)
  unfold size; positivity
def D (A K:ℕ) (hK:16≤K) : ℝ≥0 := ⟨size A K,(size_pos hK).le⟩
theorem raw_pair {A K s d:ℕ} (hA:90≤A) (hK:16≤K) (hdy:K=2^s) (hCut:A^2≤K)
    {U:V (Fin d)→ℝ} {κ r:ℝ} (hk:1≤κ) (hr:0<r) (hr1:r≤1)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:V (Fin d)) (hmode:∀x,U x₀≤U x) (u:Times) :
    let F := posteriorFrame hA hK hdy hCut hk hsc hU hLip x₀ hmode
    let φ := fun y:Triple (Fin d)=>correction F hr hr1 u y.1 y.2
    ContDiff ℝ ω φ ∧ Price φ (D A K hK) (6*D A K hK/⟨r,hr.le⟩) := by
  intro F φ
  let g := scaledCorrection F hr hr1 u (0:V (Fin d))
  let P := unscale (X:=V (Fin d)) (E:=V (Fin d)×V (Fin d)) r
  have he : φ = g ∘ P := by
    funext y
    change correction F hr hr1 u y.1 y.2 = correction F hr hr1 u (0+r • (r⁻¹ • y.1)) y.2
    rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul,zero_add]
  have jet (z:Triple (Fin d)) (n:ℕ) (hn:0<n) (hn3:n≤3) :=
    scheduled_scaled_pair_derivatives hA hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode 0 u (P z) hn hn3
  have hg : ContDiff ℝ ω g := (jet 0 1 (by decide) (by decide)).1
  have hφ : ContDiff ℝ ω φ := he ▸ hg.comp P.contDiff
  have cap (n:ℕ) (hn:0<n) (hn3:n≤3) (z:Triple (Fin d)) :
      ‖iteratedFDeriv ℝ n φ z‖≤n.factorial*(14680064*(Precision.q A K)⁻¹^9*Precision.a A K*r)*(3:ℝ)^n*(r⁻¹)^n := by
    rw [he]; exact unscale_jet hr hr1 g hg z n _ (jet z n hn hn3).2
  have hs := hφ.differentiable (by simp)
  refine ⟨hφ,hs,lipschitzWith_of_nnnorm_fderiv_le hs (fun z=>?_),
    lipschitzWith_of_nnnorm_fderiv_le (hφ.fderiv_right (m:=1) (by simp)).differentiable_one (fun z=>?_)⟩
  · apply NNReal.coe_le_coe.mp
    change ‖fderiv ℝ φ z‖ ≤ size A K
    rw [←norm_iteratedFDeriv_one]
    apply (cap 1 (by decide) (by decide) z).trans_eq
    norm_num [size]; field_simp; ring
  · apply NNReal.coe_le_coe.mp
    change ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ 6 * size A K / r
    rw [second_norm]
    apply (cap 2 (by decide) (by decide) z).trans_eq
    norm_num [size]; field_simp; ring
end
end ColdStartV13.VisitTerminalBlockPrice
#print axioms ColdStartV13.VisitTerminalBlockPrice.raw_pair
