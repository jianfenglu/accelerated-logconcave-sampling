import ColdStartV13.VisitTerminalPhysicalSideSlice
namespace ColdStartV13.VisitTerminalTameSideMoment
open Set Real MeasureTheory
open ColdStartV13.VisitTerminalSignedNativeNumerator (Relative)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ContDiff ENNReal
noncomputable section
set_option maxHeartbeats 850000
variable {X K E:Type*}
 [NormedAddCommGroup X][InnerProductSpace ℝ X][FiniteDimensional ℝ X][MeasurableSpace X][BorelSpace X]
 [NormedAddCommGroup K][InnerProductSpace ℝ K][FiniteDimensional ℝ K][MeasurableSpace K][BorelSpace K]
 [NormedAddCommGroup E][NormedSpace ℝ E]

/-- The original per-N positive Gaussian density and its signed ratio give
finiteness separately on every N fibre. Constants remain allowed to depend
on N; the quantitative fourth bound used later is still a single joint one. -/
theorem actual (p:X×K→ℝ){j:ℕ}(hp:TameRatio p j)
    (F:X×K→E)(hF:Continuous F)(hR:Relative (fun z=>p z • F z) p):
    MemLp F 2 (densityLaw ((volume:Measure X).prod (volume:Measure K)) p):=by
  let m:Measure (X×K):=(volume:Measure X).prod (volume:Measure K)
  obtain ⟨hP,A,L,c,b,D,hA,hL,hc,hb,hD,hUp,hLo,hDr⟩:=hp
  have pp(z:X×K):0<p z:=lt_of_lt_of_le (by positivity) (hLo z)
  obtain ⟨B,hB,k,hR₀⟩:=hR 0
  have hN(z:X×K):‖F z‖≤B*(1+‖z‖)^k:=by
    have H:=hR₀ z
    rw [norm_iteratedFDeriv_zero,norm_smul,Real.norm_of_nonneg (pp z).le,mul_comm (p z)] at H
    exact le_of_mul_le_mul_right H (pp z)
  refine (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).2 ?_
  change Integrable (fun z=>‖F z‖^2) (m.withDensity (ENNReal.ofReal ∘ p))
  apply (integrable_withDensity_iff_integrable_smul' hP.continuous.measurable.ennreal_ofReal
    (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top))).2
  obtain ⟨L₀,hL₀,hX⟩:=SourceGaussianTails.polynomial_absorbed_in_gaussian hc (k+k)
  let K₀:=A*B^2*L₀
  have hK:0≤K₀:=by dsimp [K₀];positivity
  refine ((VisitTerminalPhysicalSideSlice.gauss_prod (X:=X) (V:=K) (show 0<c/2 by positivity)).const_mul K₀).mono'
    ((((ENNReal.measurable_toReal.comp hP.continuous.measurable.ennreal_ofReal).smul (hF.norm.pow 2).measurable).aestronglyMeasurable))
    (ae_of_all _ (fun z=>?_ ))
  change ‖(ENNReal.ofReal (p z)).toReal • ‖F z‖^2‖≤K₀*exp (-(c/2)*‖z‖^2)
  rw [ENNReal.toReal_ofReal (pp z).le,smul_eq_mul,Real.norm_of_nonneg (mul_nonneg (pp z).le (sq_nonneg _))]
  calc
    _ ≤ (A*exp (-c*‖z‖^2))*(B*(1+‖z‖)^k)^2:=
      mul_le_mul (hUp z) (pow_le_pow_left₀ (norm_nonneg _) (hN z) 2) (sq_nonneg _) (by positivity)
    _ = (A*B^2)*((1+‖z‖)^(k+k)*exp (-c*‖z‖^2)):=by rw [pow_add,mul_pow];ring
    _ ≤ _:=((mul_le_mul_of_nonneg_left (hX _ (norm_nonneg z)) (by positivity)).trans_eq (by dsimp [K₀];ring))
end
end ColdStartV13.VisitTerminalTameSideMoment
#print axioms ColdStartV13.VisitTerminalTameSideMoment.actual
namespace ColdStartV13.VisitTerminalPhysicalSideDisintegration
open Set Real MeasureTheory ProbabilityTheory
open ColdStartV13.VisitTerminalSignedNativeNumerator (Relative)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.VisitPositiveNormalizedFibre
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ENNReal ProbabilityTheory ContDiff
noncomputable section
set_option maxHeartbeats 1000000
variable {N X K E:Type*}
 [NormedAddCommGroup N][InnerProductSpace ℝ N][FiniteDimensional ℝ N][MeasurableSpace N][BorelSpace N]
 [NormedAddCommGroup X][InnerProductSpace ℝ X][FiniteDimensional ℝ X][MeasurableSpace X][BorelSpace X]
 [NormedAddCommGroup K][InnerProductSpace ℝ K][FiniteDimensional ℝ K][MeasurableSpace K][BorelSpace K]
 [NormedAddCommGroup E][NormedSpace ℝ E]

/-- Disintegrate the original full side-tagged bank, no independence of
N and the physical Y/old nuisance rows. Fibrewise smoothness and the mark's finite L² follow at
each side from the exact Gaussian-polynomial density. The quantitative
fourth later still uses just one original joint moment. -/
theorem actual (μ:Measure (N×(X×K)))[IsProbabilityMeasure μ]
    (p:N×(X×K)→ℝ)(hp:ContDiff ℝ ω p)(hT:TameRatio p 1)(hpR:Relative p p)
    (F:N×(X×K)→E)(hF:ContDiff ℝ ∞ F)(hFR:Relative (fun z=>p z • F z) p)
    (hμ:μ=densityLaw ((volume:Measure N).prod ((volume:Measure X).prod (volume:Measure K))) p):
    let m:Measure (X×K):=(volume:Measure X).prod (volume:Measure K)
    let τ:=fibre m (ENNReal.ofReal ∘ p)
    let P:=μ.fst
    let W:=fun n=>∫z,p (n,z) ∂m
    let p₀:=fun n z=>p (n,z)/W n
    let F₀:=fun n z=>F (n,z)
    IsMarkovKernel τ ∧ μ=P ⊗ₘ τ ∧ P=densityLaw volume W ∧
    (∀n,τ n=densityLaw m (p₀ n)) ∧
    (∀n,ContDiff ℝ ω (p₀ n) ∧ TameRatio (p₀ n) 1 ∧ Relative (p₀ n) (p₀ n) ∧
       (∀z,0<p₀ n z) ∧ ContDiff ℝ ∞ (F₀ n) ∧ Relative (fun z=>p₀ n z • F₀ n z) (p₀ n)) ∧
    ∀n,MemLp (F₀ n) 2 (τ n):=by
  intro m τ P W p₀ F₀
  let q:=ENNReal.ofReal ∘ p
  have qm:Measurable q:=hp.continuous.measurable.ennreal_ofReal
  have hT₀:=hT
  obtain ⟨_,B,L,b,d,A,hB,hL,hb,hd,hA,hU,hLo,hR⟩:=hT
  have pp(z:N×(X×K)):0<p z:=lt_of_lt_of_le (by positivity) (hLo z)
  have hS(n:N):ContDiff ℝ ω (fun z:X×K=>p (n,z)):=hp.comp (contDiff_const.prodMk contDiff_id)
  have hI(n:N):Integrable (fun z:X×K=>p (n,z)) m:=by
    refine ((VisitTerminalPhysicalSideSlice.gauss_prod (X:=X) (V:=K) hb).const_mul B).mono'
      (hS n).continuous.aestronglyMeasurable (ae_of_all _ fun z=>?_ )
    rw [Real.norm_of_nonneg (pp _).le]
    exact (hU _).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le (n,z)) 2) (neg_nonpos.mpr hb.le))) hB.le)
  have pos(n:N):0<W n:=integral_pos_of_integrable_nonneg_nonzero (x:=(0:X×K))
    (hS n).continuous (hI n) (fun z=>(pp _).le) (pp _).ne'
  have hM(n:N):mass m q n=ENNReal.ofReal (W n):=
    (ofReal_integral_eq_lintegral_ofReal (hI n) (ae_of_all _ (fun z=>(pp _).le))).symm
  have ht(n:N):mass m q n≠⊤:=by rw [hM];exact ENNReal.ofReal_ne_top
  have h0(n:N):mass m q n≠0:=by rw [hM];exact (ENNReal.ofReal_pos.mpr (pos n)).ne'
  have kr:IsMarkovKernel τ:=fibre_markov _ _ qm h0 ht
  let _:IsMarkovKernel τ:=kr
  have he:densityLaw (volume:Measure N) W=volume.withDensity (mass m q):=by
    unfold densityLaw
    congr 1
    funext n
    exact (hM n).symm
  have rel:μ=densityLaw (volume:Measure N) W ⊗ₘ τ:=by
    rw [hμ,he]
    exact disintegration_identity _ _ q qm h0 ht
  have lawP:P=densityLaw volume W:=by
    let : SFinite (densityLaw (volume:Measure N) W):=by unfold densityLaw;infer_instance
    change μ.fst=_
    rw [rel,Measure.fst_compProd]
  have laws:μ=P ⊗ₘ τ:=by rw [lawP];exact rel
  have fibreP(n:N):τ n=densityLaw m (p₀ n):=by
    rw [show τ n=_ from fibre_apply _ q qm n,hM]
    unfold densityLaw
    congr 1
    funext z
    change (ENNReal.ofReal (W n))⁻¹*ENNReal.ofReal (p (n,z))=ENNReal.ofReal (p (n,z)/W n)
    rw [←ENNReal.ofReal_inv_of_pos (pos n),←ENNReal.ofReal_mul (inv_nonneg.mpr (pos n).le),div_eq_mul_inv,mul_comm]
  have reg(n:N):ContDiff ℝ ω (p₀ n) ∧ TameRatio (p₀ n) 1 ∧ Relative (p₀ n) (p₀ n) ∧
      (∀z,0<p₀ n z) ∧ ContDiff ℝ ∞ (F₀ n) ∧ Relative (fun z=>p₀ n z • F₀ n z) (p₀ n):=by
    obtain ⟨_,hC,t,_,r⟩:=VisitTerminalPhysicalSideSlice.actual p hp hT₀ p (hp.of_le (by simp)) hpR n
    obtain ⟨_,_,_,_,rF⟩:=VisitTerminalPhysicalSideSlice.actual p hp hT₀
      (fun z=>p z • F z) ((hp.of_le (by simp)).smul hF) hFR n
    have rr:Relative (p₀ n) (p₀ n):=by simpa only [p₀,div_eq_mul_inv,smul_eq_mul,mul_comm] using r
    have rf:Relative (fun z=>p₀ n z • F₀ n z) (p₀ n):=by simpa only [p₀,F₀,div_eq_mul_inv,smul_smul,mul_comm] using rF
    exact ⟨hC,t,rr,fun z=>div_pos (pp _) (pos n),hF.comp (contDiff_const.prodMk contDiff_id),rf⟩
  have fL2(n:N):MemLp (F₀ n) 2 (τ n):=by
    rw [fibreP]
    obtain ⟨_,t,_,_,hF₀,hFR₀⟩:=reg n
    exact VisitTerminalTameSideMoment.actual (p₀ n) t (F₀ n) hF₀.continuous hFR₀
  exact ⟨kr,laws,lawP,fibreP,reg,fL2⟩
end
end ColdStartV13.VisitTerminalPhysicalSideDisintegration
#print axioms ColdStartV13.VisitTerminalPhysicalSideDisintegration.actual
