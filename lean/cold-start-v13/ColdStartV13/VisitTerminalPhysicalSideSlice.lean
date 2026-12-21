import ColdStartV13.VisitTerminalSameLawMarkQuotient
namespace ColdStartV13.VisitTerminalPhysicalSideSlice
open Set Real MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitTerminalSignedNativeNumerator ColdStartV13.VisitTerminalObservedSignedPayload
open ColdStartV13.VisitFiniteGaussianProjection ColdStartV13.RelativeDeBruijn
open scoped ENNReal ContDiff
noncomputable section
set_option maxHeartbeats 900000
variable {A X V E:Type*}[NormedAddCommGroup A][NormedSpace ℝ A]
 [NormedAddCommGroup X][InnerProductSpace ℝ X][FiniteDimensional ℝ X][MeasurableSpace X][BorelSpace X]
 [NormedAddCommGroup V][InnerProductSpace ℝ V][FiniteDimensional ℝ V][MeasurableSpace V][BorelSpace V]
 [NormedAddCommGroup E][NormedSpace ℝ E]

/-- The physical conditional product Haar law uses the ambient max norm,
not a fictitious Hilbert product structure. -/
theorem gauss_prod {c:ℝ}(hc:0<c):
    Integrable (fun z:X×V=>exp (-c*‖z‖^2)) ((volume:Measure X).prod (volume:Measure V)):=by
  have hX:=PosteriorEntropyEnvelope.gaussian_volume_integrable (E:=X) (by positivity:0<c/2)
  have hV:=PosteriorEntropyEnvelope.gaussian_volume_integrable (E:=V) (by positivity:0<c/2)
  have hG := hX.mul_prod hV
  refine hG.mono' (by fun_prop) (ae_of_all _ (fun z=>?_ ))
  have h₁:‖z.1‖^2≤‖z‖^2:=pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le _) 2
  have h₂:‖z.2‖^2≤‖z‖^2:=pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le _) 2
  rw [Real.norm_of_nonneg (exp_nonneg _),←exp_add]
  exact exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left h₁ hc.le,mul_le_mul_of_nonneg_left h₂ hc.le])

/-- Restrict to the original N stratum while retaining the exact positive
Haar density; its normalization is a real constant at fixed N. The signed
numerator retains its own ratio to this normalized density. -/
theorem actual (p:A×(X×V)→ℝ)(hP:ContDiff ℝ ω p)(ht:TameRatio p 1)
    (F:A×(X×V)→E)(hF:ContDiff ℝ ∞ F)(hR:Relative F p)(q:A):
    let γ:Measure (X×V):=(volume:Measure X).prod (volume:Measure V)
    let m:=∫z:X×V,p (q,z) ∂γ
    let s:=fun z:X×V=>p (q,z)/m
    let G:=fun z:X×V=>m⁻¹ • F (q,z)
    0<m ∧ ContDiff ℝ ω s ∧ TameRatio s 1 ∧
    ContDiff ℝ ∞ G ∧ Relative G s:=by
  intro γ m s G
  obtain ⟨hC,C,L,c,b,D,hC₀,hL,hc,hb,hD,hUp,hLo,hD'⟩:=ht
  let S:=fun z:X×V=>(q,z)
  have hS:ContDiff ℝ ω S:=contDiff_const.prodMk contDiff_id
  have hp(z:A×(X×V)):0<p z:=lt_of_lt_of_le (by positivity) (hLo z)
  have hi:Integrable (fun z:X×V=>p (q,z)) γ:=by
    refine (gauss_prod (X:=X) (V:=V) hc).const_mul C |>.mono'
      ((hP.comp hS).continuous.aestronglyMeasurable) (ae_of_all _ (fun z=>?_ ))
    rw [Real.norm_of_nonneg (hp _).le]
    refine (hUp _).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hC₀.le)
    exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le (q,z)) 2) (neg_nonpos.mpr hc.le)
  have hm:0<m:=integral_pos_of_integrable_nonneg_nonzero (x:=(0:X×V))
    (hP.comp hS).continuous hi (fun z=>(hp _).le) (hp _).ne'
  let I: (X×V)→L[ℝ](A×(X×V)):=ContinuousLinearMap.inr ℝ A (X×V)
  let Z:=fun z:A×(X×V)=>(q,0)+z
  have hZ:ContDiff ℝ ω Z:=contDiff_const.add contDiff_id
  have hZI(z:X×V):Z (I z)=(q,z):=by simp [Z,I]
  have hq(z:X×V):1+‖(q,z)‖≤(1+‖q‖)*(1+‖z‖):=by
    have hmax:‖(q,z)‖≤‖q‖+‖z‖:=max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    nlinarith only [hmax,mul_nonneg (norm_nonneg q) (norm_nonneg z)]
  have hFZ:ContDiff ℝ ∞ (F ∘ Z):=hF.comp (hZ.of_le (by simp))
  have hFR:Relative (F ∘ Z) (p ∘ Z):=by
    intro n
    obtain ⟨B,hB,k,hK⟩:=hR n
    let a:ℝ:=1+‖((q,0):A×(X×V))‖
    refine ⟨B*a^k,by positivity,k,?_⟩
    intro z
    change ‖iteratedFDeriv ℝ n (fun x=>F (((q,0):A×(X×V))+x)) z‖≤_
    rw [iteratedFDeriv_comp_add_left]
    change ‖iteratedFDeriv ℝ n F (Z z)‖≤_
    have e:1+‖Z z‖≤a*(1+‖z‖):=by
      have HH:=norm_add_le ((q,0):A×(X×V)) z
      dsimp only [Z,a]
      nlinarith only [HH,mul_nonneg (norm_nonneg ((q,0):A×(X×V))) (norm_nonneg z)]
    calc
      _ ≤ B * (1 + ‖Z z‖)^k * p (Z z) := hK (Z z)
      _ ≤ B * (a * (1 + ‖z‖))^k * p (Z z) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e _) hB) (hp _).le
      _ = B * a^k * (1 + ‖z‖)^k * p (Z z) := by rw [mul_pow]; ring
  have hGs:ContDiff ℝ ∞ (fun z:X×V=>F (q,z)):=hF.comp (hS.of_le (by simp))
  have hGR:Relative (fun z:X×V=>F (q,z)) (fun z:X×V=>p (q,z)):=by
    have eqF : (F ∘ Z) ∘ (I : (X×V)→A×(X×V)) = (fun z => F (q,z)) :=
      funext fun z => congrArg F (hZI z)
    have eqP : (p ∘ Z) ∘ (I : (X×V)→A×(X×V)) = (fun z => p (q,z)) :=
      funext fun z => congrArg p (hZI z)
    rw [← eqF, ← eqP]
    exact pull hFZ hFR (fun z => (hp (Z z)).le) I
  have hs:ContDiff ℝ ω s:=(hP.comp hS).div_const _
  refine ⟨hm,hs,⟨hs.of_le (by simp),C/m,(L*exp (-b*‖q‖^2))/m,c,b,D*(1+‖q‖),
    by positivity,by positivity,hc,hb,by positivity,?_,?_,?_⟩,hGs.const_smul _,?_⟩
  · intro z
    change p (q,z)/m≤C/m*exp (-c*‖z‖^2)
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hm.le
    refine (hUp _).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hC₀.le)
    exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le (q,z)) 2) (neg_nonpos.mpr hc.le)
  · intro z
    change ((L*exp (-b*‖q‖^2))/m)*exp (-b*‖z‖^2)≤p (q,z)/m
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hm.le
    refine le_trans ?_ (hLo _)
    rw [mul_assoc,←exp_add]
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hL.le
    have h:‖(q,z)‖^2≤‖q‖^2+‖z‖^2:=by
      change (max ‖q‖ ‖z‖)^2≤_
      rcases le_total ‖q‖ ‖z‖ with h|h
      · rw [max_eq_right h];nlinarith only [sq_nonneg ‖q‖]
      · rw [max_eq_left h];nlinarith only [sq_nonneg ‖z‖]
    nlinarith only [mul_le_mul_of_nonneg_left h hb.le]
  · intro z
    have eqD : HasFDerivAt S I z:=hasFDerivAt_prodMk_right q z
    have hsEq : s = (fun x : X×V => m⁻¹ • p (S x)) := by
      funext x
      change p (q,x)/m = m⁻¹ * p (q,x)
      rw [div_eq_mul_inv, mul_comm]
    have fdEq : fderiv ℝ s z = m⁻¹ • (fderiv ℝ p (q,z)).comp I := by
      rw [hsEq]
      exact (((hC.differentiable_one (q,z)).hasFDerivAt.comp z eqD).const_smul (m⁻¹)).fderiv
    rw [fdEq,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hm.le)]
    have i:‖I‖≤1:=ContinuousLinearMap.norm_inr_le_one ℝ A (X×V)
    have hDq : ‖(fderiv ℝ p (q,z)).comp I‖ ≤ D*((1+‖q‖)*(1+‖z‖))*p (q,z) := by
      calc
        _ ≤ ‖fderiv ℝ p (q,z)‖ * ‖I‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℝ p (q,z)‖ := mul_le_of_le_one_right (norm_nonneg (fderiv ℝ p (q,z))) i
        _ ≤ D*(1+‖(q,z)‖)^1*p (q,z) := hD' _
        _ ≤ _ := by rw [pow_one]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hq z) hD) (hp _).le
    exact (mul_le_mul_of_nonneg_left hDq (inv_nonneg.mpr hm.le)).trans_eq (by
      change m⁻¹*(D*((1+‖q‖)*(1+‖z‖))*p (q,z))=D*(1+‖q‖)*(1+‖z‖)^1*(p (q,z)/m)
      rw [pow_one,div_eq_mul_inv];ring)
  · simpa only [G,s,div_eq_mul_inv] using scale hGs hGR (inv_pos.mpr hm)
end
end ColdStartV13.VisitTerminalPhysicalSideSlice
#print axioms ColdStartV13.VisitTerminalPhysicalSideSlice.actual
