import ColdStartV13.VisitTerminalBetaOldPairGaussianEnvelope
import ColdStartV13.VisitTerminalBetaGaussianNeighborhood
import ColdStartV13.VisitTerminalBetaJointGaussianEnvelope
import ColdStartV13.VisitTerminalBetaGaussianTangentPrice
import ColdStartV13.VisitTerminalBetaGaussianPolynomialSplit

namespace ColdStartV13.VisitTerminalBetaJointTameDomain
open Real Set Filter
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.VisitTerminalBetaGaussianJet
open ColdStartV13.VisitTerminalBetaGaussianDensityJet (density positive)
open ColdStartV13.VisitTerminalBetaGaussianCoercive (decay decay_pos)
open scoped Topology
noncomputable section
variable {S A E : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- True old Haar likelihood times physical normalized row density:
simultaneous two-sided Gaussian envelopes and an absolutely
integrable Gaussian tangent, on one actual beta neighborhood. No
mode-uniform estimates on normalized conditional laws are required. -/
theorem actual (f : S×A→ℝ) (hf : TameRatio f 1) (Z : A→L[ℝ](E×E))
    (k K χ : ℝ) (hK : 0<K) {b : ℝ} (hb : b≠0) (hv : 0<var χ b) :
    let F := fun t (s : S) (o : E) (y : A)=>f (s,y)*density k K χ t (Z y) o
    let Df := fun t (s : S) (o : E) (y : A)=>F t s o y*
      (rate χ t (Z y) o+k*varDeriv χ t/(var χ t))
    ∃ D : Set ℝ, D∈𝓝 b ∧
    ∃ X L Y a d r A₁ B₁ C₁ : ℝ,
      0<X ∧ 0<L ∧ 0≤Y ∧ 0<a ∧ 0<d ∧ 0<r ∧ 0<A₁ ∧ 0<B₁ ∧ 0<C₁ ∧
      ∀ t∈D, t≠0 ∧ 0<var χ t ∧
      ∀ s o y, 0<F t s o y ∧
        F t s o y≤ X*exp (-(a*‖s‖^2+d*‖o‖^2+r*‖y‖^2)) ∧
        L*exp (-(A₁*‖s‖^2+B₁*‖o‖^2+C₁*‖y‖^2))≤F t s o y ∧
        ‖Df t s o y‖≤Y*exp (-(a*‖s‖^2+(d/2)*‖o‖^2+(r/2)*‖y‖^2)) := by
  intro F Df
  obtain ⟨C,L,a,A₁,hC,hL,ha,hA₁,hUp,hLo⟩ :=
    VisitTerminalBetaOldPairGaussianEnvelope.actual f hf
  obtain ⟨D,hD,v₀,V,N₀,N₁,U,U',H,hv₀,hN₀,hU,hU',hH,hNb⟩ :=
    VisitTerminalBetaGaussianNeighborhood.actual k K χ hb hK hv
  let M := U*‖Z‖
  let M' := U'*‖Z‖
  let d := decay a M V
  let r := a/2
  let B₁ := v₀⁻¹
  let C₁ := A₁+M^2/v₀
  let Q := ((M+1)*M')/v₀+((M+1)^2*H)/(2*v₀^2)+|k| *H/v₀
  have hM : 0≤M := mul_nonneg hU Z.opNorm_nonneg
  have hM' : 0≤M' := mul_nonneg hU' Z.opNorm_nonneg
  have hV : 0<V := hv.trans_le (hNb b (mem_of_mem_nhds hD)).2.2.1
  have hN₁ : 0<N₁ := hN₀.trans_le
    ((hNb b (mem_of_mem_nhds hD)).2.2.2.1.trans (hNb b (mem_of_mem_nhds hD)).2.2.2.2.1)
  have hd : 0<d := decay_pos ha hV
  have hr : 0<r := by dsimp [r]; positivity
  have hQ : 0≤Q := by dsimp [Q]; positivity
  obtain ⟨J,hJ,hJ'⟩ := VisitTerminalBetaGaussianPolynomialSplit.actual hr hd
  refine ⟨D,hD,C*N₁,L*N₀,(C*N₁)*Q*J,a,d,r,A₁,B₁,C₁,by positivity,by positivity,
    by positivity,ha,hd,hr,hA₁,by dsimp [B₁];positivity,by dsimp [C₁];positivity,?_⟩
  intro t ht
  obtain ⟨ht₀,hvL,hvU,hNL,hNU,hU₀,hU₁,hH'⟩ := hNb t ht
  have hvt : 0<var χ t := hv₀.trans_le hvL
  refine ⟨ht₀,hvt,?_⟩
  intro s o y
  let z := Z y
  have hZ : ‖z‖≤‖Z‖*‖y‖ := Z.le_opNorm y
  have hz₁ : ‖z.1‖≤‖z‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have hz₂ : ‖z.2‖≤‖z‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  have hm : ‖center z t‖≤M*‖y‖ := by
    have h := norm_add_le (t • z.1) ((t⁻¹-t) • z.2)
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs] at h
    apply h.trans
    calc
      _ ≤ |t| *‖z‖+|t⁻¹-t| *‖z‖ := add_le_add
        (mul_le_mul_of_nonneg_left hz₁ (abs_nonneg _)) (mul_le_mul_of_nonneg_left hz₂ (abs_nonneg _))
      _ = (|t|+|t⁻¹-t|)*‖z‖ := by ring
      _ ≤ U*(‖Z‖*‖y‖) := mul_le_mul hU₀ hZ (norm_nonneg _) hU
      _ = _ := by dsimp [M]; ring
  have hdm : ‖centerDeriv z t‖≤M'*‖y‖ := by
    have h := norm_sub_le z.1 ((1+(t^2)⁻¹) • z.2)
    rw [norm_smul,Real.norm_eq_abs] at h
    apply h.trans
    calc
      _ ≤ ‖z‖+|1+(t^2)⁻¹| *‖z‖ := add_le_add hz₁ (mul_le_mul_of_nonneg_left hz₂ (abs_nonneg _))
      _ = (1+|1+(t^2)⁻¹|)*‖z‖ := by ring
      _ ≤ U'*(‖Z‖*‖y‖) := mul_le_mul hU₁ hZ (norm_nonneg _) hU'
      _ = _ := by dsimp [M']; ring
  have hP : 0<f (s,y) := (mul_pos hL (exp_pos _)).trans_le (hLo s y)
  have hF : 0<F t s o y := mul_pos hP (positive k K χ t hK hvt z o)
  obtain ⟨hU₁,hL₁⟩ := VisitTerminalBetaJointGaussianEnvelope.actual k K χ t z o
    hP.le hC.le hL.le ha hM (norm_nonneg y) hv₀ hvL hvU hNL hN₀.le hNU hm
    (hUp s y) (hLo s y)
  have hRate := VisitTerminalBetaGaussianTangentPrice.actual χ t k z o hv₀ hvL
    (norm_nonneg y) hM hM' hm hdm hH'
  refine ⟨hF,hU₁,?_,?_⟩
  · rw [show B₁*‖o‖^2=‖o‖^2/v₀ by simp only [B₁,div_eq_mul_inv,mul_comm]]
    exact hL₁
  · change ‖F t s o y*(rate χ t z o+k*varDeriv χ t/(var χ t))‖≤_
    rw [norm_mul,norm_of_nonneg hF.le,Real.norm_eq_abs]
    calc
      _ ≤ (C*N₁*exp (-(a*‖s‖^2+d*‖o‖^2+r*‖y‖^2)))*(Q*(1+‖y‖+‖o‖)^2) :=
        mul_le_mul hU₁ hRate (abs_nonneg _) (by positivity)
      _ = (C*N₁*Q*exp (-(a*‖s‖^2)))*((1+‖y‖+‖o‖)^2*exp (-r*‖y‖^2-d*‖o‖^2)) := by
        rw [show -(a*‖s‖^2+d*‖o‖^2+r*‖y‖^2)=-(a*‖s‖^2)+(-r*‖y‖^2-d*‖o‖^2) by ring,exp_add]
        ring
      _ ≤ (C*N₁*Q*exp (-(a*‖s‖^2)))*(J*exp (-(r/2)*‖y‖^2-(d/2)*‖o‖^2)) :=
        mul_le_mul_of_nonneg_left (hJ' _ _ (norm_nonneg _) (norm_nonneg _)) (by positivity)
      _ = _ := by
        rw [show -(a*‖s‖^2+(d/2)*‖o‖^2+(r/2)*‖y‖^2)=
          -(a*‖s‖^2)+(-(r/2)*‖y‖^2-(d/2)*‖o‖^2) by ring,exp_add]
        ring

end
end ColdStartV13.VisitTerminalBetaJointTameDomain
#print axioms ColdStartV13.VisitTerminalBetaJointTameDomain.actual
