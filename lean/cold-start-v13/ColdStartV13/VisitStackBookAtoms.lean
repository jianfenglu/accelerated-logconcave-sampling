import ColdStartV13.VisitStackActualGainLag
import ColdStartV13.VisitFreshPairEnergy
import ColdStartV13.VisitFreshPairInverse
import ColdStartV13.VisitStackPaidRiesz
import ColdStartV13.VisitStackScaledReadIdentity
import ColdStartV13.VisitStackTapeLagRouting
import ColdStartV13.VisitStackLocalLagLift
import ColdStartV13.VisitStackActualRelativeLog
import ColdStartV13.VisitFreshJointScore

namespace ColdStartV13.VisitStackBookSourceSmooth
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap Real
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitFreshPullback
open ColdStartV13.VisitFreshPiola ColdStartV13.VisitFreshJointScore
open ColdStartV13.VisitFreshPairEnergy ColdStartV13.VisitFreshPairInverse
open ColdStartV13.GaussianObservation ColdStartV13.GaussianObservationTwo
open ColdStartV13.GaussianPosterior ColdStartV13.GaussianConvolution
open ColdStartV13.VisitStackActualGainLag
open private gaussianPDF'_pos forceWeight_pos from ColdStartV13.VisitFreshPullback
open private smoothed_eq log_prior det_C2 from ColdStartV13.VisitFreshJointScore
open private det_C2_general from ColdStartV13.VisitFreshPairEnergy
open private pos_normalizer from ColdStartV13.GaussianObservation
open scoped ContDiff
noncomputable section
variable {X B : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B]

/-- All genuine fibers of the chart book have nonsingular Jacobian.
No determinant orientation is needed for this inference or for log. -/
theorem fibre_nz (θ : X→B≃ᵐB)
    (hF : Differentiable ℝ (fun z : X×B=>θ z.1 z.2))
    (hI : Differentiable ℝ (fun z : X×B=>(θ z.1).symm z.2))
    (z : X×B) : (fderiv ℝ (θ z.1) z.2).det≠0 := by
  have hi : Differentiable ℝ (fun w : B=>(z.1,w)) := fun w=>
    (hasFDerivAt_prodMk_right (𝕜:=ℝ) z.1 w).differentiableAt
  have h := fderiv_comp z.2 ((hI.comp hi) (θ z.1 z.2)) ((hF.comp hi) z.2)
  have he : ((fun w : B=>(θ z.1).symm w) ∘ fun w=>θ z.1 w) = id :=
    funext (θ z.1).symm_apply_apply
  change fderiv ℝ ((fun w : B=>(θ z.1).symm w) ∘ fun w=>θ z.1 w) z.2=
    (fderiv ℝ (θ z.1).symm (θ z.1 z.2)).comp (fderiv ℝ (θ z.1) z.2) at h
  rw [he,fderiv_id] at h
  have hd := congrArg (fun L : B→L[ℝ]B=>L.det) h
  change LinearMap.det (LinearMap.id : B→ₗ[ℝ]B) =
    LinearMap.det ((fderiv ℝ (θ z.1).symm (θ z.1 z.2)).toLinearMap.comp
      (fderiv ℝ (θ z.1) z.2).toLinearMap) at hd
  rw [LinearMap.det_id,LinearMap.det_comp] at hd
  intro h0
  rw [show LinearMap.det (fderiv ℝ (θ z.1) z.2).toLinearMap=0 from h0,mul_zero] at hd
  exact one_ne_zero hd

variable {d : ℕ}
local notation "E" => Space d
local notation "A" => E×E
local notation "P" => E×A

/-- No additional numerical premise: actual local signed thermal
references and a C³ diffeomorphism give the C² source defect. -/
theorem pair_regular (μ : Measure E) [IsProbabilityMeasure μ] {r g₁ g₂ : ℝ}
    (hr : 0<r) (hg : g₁^2+g₂^2<1) (θ : E→A≃ᵐA)
    (hF : ContDiff ℝ 3 (fun z : P=>θ z.1 z.2))
    (hI : ContDiff ℝ 3 (fun z : P=>(θ z.1).symm z.2)) :
    ContDiff ℝ 2 (pairLog μ r g₁ g₂ θ) ∧
    ∀z,(jac (fun a : P=>θ a.1 a.2) z).det≠0 := by
  let ψ := fun z : P=>θ z.1 z.2
  let D := fun z : P=>fderiv ℝ (θ z.1) z.2
  let s := noiseScale g₁ g₂
  have hs : 0<s := by
    dsimp [s]
    rw [noiseScale,gainNorm,sq_sqrt (by positivity)]
    exact Real.sqrt_pos.mpr (sub_pos.mpr hg)
  have hψ : Differentiable ℝ ψ := hF.differentiable (by norm_num)
  have hD (z : P) : (D z).det≠0 := fibre_nz θ hψ (hI.differentiable (by norm_num)) z
  refine ⟨?_,fun z=>by rw [jac_eq_fibre ψ hψ z]; exact hD z⟩
  have he : pairLog μ r g₁ g₂ θ=fun z : P=>
      (1/2:ℝ)*(‖(ψ z).1‖^2+‖(ψ z).2‖^2-‖z.2.1‖^2-‖z.2.2‖^2)+
      smoothedPotential μ (r*s) (z.1+r • (g₁ • (ψ z).1+g₂ • (ψ z).2))-
      smoothedPotential μ r z.1-Real.log (D z).det := by
    funext z
    have hpos (v : A) : 0<gaussianPairPDF v := mul_pos (gaussianPDF'_pos _) (gaussianPDF'_pos _)
    have hw : 0<pairForceWeight μ z.1 r g₁ g₂ (ψ z) := forceWeight_pos μ z.1 hr hs _ _
    have hc (t : ℝ) (ht : 0<t) (x : E) : 0<prefactor E t*normalizer μ t x :=
      mul_pos (by unfold prefactor;positivity) (pos_normalizer μ t x)
    unfold pairLog chartLog
    rw [log_div (hpos z.2).ne' (mul_ne_zero (mul_ne_zero (hpos _).ne' hw.ne') (hD z)),
      log_mul (mul_ne_zero (hpos _).ne' hw.ne') (hD z),log_mul (hpos _).ne' hw.ne']
    simp only [gaussianPairPDF,log_mul (gaussianPDF'_pos _).ne' (gaussianPDF'_pos _).ne',
      log_prior,pairForceWeight,forceWeight,backProjection_center,
      log_div (hc _ (mul_pos hr hs) _).ne' (hc _ hr _).ne',smoothed_eq,D,ψ,s]
    ring
  rw [he]
  have hθ : ContDiff ℝ 2 ψ := hF.of_le (by norm_num)
  have hd : ContDiff ℝ 2 D := tapeJacobian_C2 ψ hF
  have hl : ContDiff ℝ 2 (fun z : P=>Real.log (D z).det) :=
    ((det_C2_general (S:=A)).comp hd).log hD
  have hc : ContDiff ℝ 2 (fun z : P=>z.1+r • (g₁ • (ψ z).1+g₂ • (ψ z).2)) :=
    contDiff_fst.add (((hθ.fst.const_smul g₁).add (hθ.snd.const_smul g₂)).const_smul r)
  have h₁ := hθ.fst.norm_sq (𝕜:=ℝ)
  have h₂ := hθ.snd.norm_sq (𝕜:=ℝ)
  have h₃ := ((contDiff_snd : ContDiff ℝ 2 (Prod.snd : P→A)).fst).norm_sq (𝕜:=ℝ)
  have h₄ := ((contDiff_snd : ContDiff ℝ 2 (Prod.snd : P→A)).snd).norm_sq (𝕜:=ℝ)
  have hk : ContDiff ℝ 2 (fun z : P=>(1/2:ℝ)*(‖(ψ z).1‖^2+‖(ψ z).2‖^2-‖z.2.1‖^2-‖z.2.2‖^2)) :=
    contDiff_const.mul (((h₁.add h₂).sub h₃).sub h₄)
  exact ((hk.add ((smoothedPotential_contDiff μ (mul_pos hr hs)).comp hc)).sub
    ((smoothedPotential_contDiff μ hr).comp contDiff_fst)).sub hl

def rootLog (μ : Measure E) (t : ℝ) (θ : E→E≃ᵐE) (y : E×E) :=
  chartLog gaussianPDF' (fun z=>gaussianPDF' z*forceWeight μ y.1 1 t (Real.sqrt (1-t^2)) z)
    (θ y.1) (fderiv ℝ (θ y.1)) y.2

theorem root_regular (μ : Measure E) [IsProbabilityMeasure μ] {t : ℝ}
    (ht : t∈Icc (0:ℝ) (1/2)) (θ : E→E≃ᵐE)
    (hF : ContDiff ℝ 3 (fun z : E×E=>θ z.1 z.2))
    (hI : ContDiff ℝ 3 (fun z : E×E=>(θ z.1).symm z.2)) :
    ContDiff ℝ 2 (rootLog μ t θ) ∧
    ∀z,(jac (fun a : E×E=>θ a.1 a.2) z).det≠0 := by
  let ψ := fun z : E×E=>θ z.1 z.2
  let D := fun z : E×E=>fderiv ℝ (θ z.1) z.2
  let s := Real.sqrt (1-t^2)
  have hs : 0<s := Real.sqrt_pos.mpr (by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)])
  have hψ : Differentiable ℝ ψ := hF.differentiable (by norm_num)
  have hD (z : E×E) : (D z).det≠0 := fibre_nz θ hψ (hI.differentiable (by norm_num)) z
  refine ⟨?_,fun z=>by rw [jac_eq_fibre ψ hψ z]; exact hD z⟩
  have he : rootLog μ t θ=fun z : E×E=>
      (1/2:ℝ)*(‖ψ z‖^2-‖z.2‖^2)+
      smoothedPotential μ (1*s) (shiftedCenter z.1 1 t (ψ z))-
      smoothedPotential μ 1 z.1-Real.log (D z).det := by
    funext z
    have hφ := gaussianPDF'_pos (ψ z)
    have hz := forceWeight_pos μ z.1 (by norm_num : 0<(1:ℝ)) hs t (ψ z)
    have hc (a : ℝ) (ha : 0<a) (y : E) : 0<prefactor E a*normalizer μ a y :=
      mul_pos (by unfold prefactor;positivity) (pos_normalizer μ a y)
    unfold rootLog chartLog
    rw [log_div (gaussianPDF'_pos z.2).ne' (mul_ne_zero (mul_ne_zero hφ.ne' hz.ne') (hD z)),
      log_mul (mul_ne_zero hφ.ne' hz.ne') (hD z),log_mul hφ.ne' hz.ne',log_prior,log_prior,
      forceWeight,log_div (hc _ (mul_pos zero_lt_one hs) _).ne' (hc _ zero_lt_one _).ne',
      smoothed_eq,smoothed_eq]
    ring
  rw [he]
  have hθ : ContDiff ℝ 2 ψ := hF.of_le (by norm_num)
  have hd : ContDiff ℝ 2 D := tapeJacobian_C2 ψ hF
  have hl : ContDiff ℝ 2 (fun z : E×E=>Real.log (D z).det) := (det_C2.comp hd).log hD
  have hc : ContDiff ℝ 2 (fun z : E×E=>shiftedCenter z.1 1 t (ψ z)) :=
    contDiff_fst.add (hθ.const_smul (1*t))
  have h₁ := hθ.norm_sq (𝕜:=ℝ)
  have h₂ := (contDiff_snd : ContDiff ℝ 2 (Prod.snd : E×E→E)).norm_sq (𝕜:=ℝ)
  have hk : ContDiff ℝ 2 (fun z : E×E=>(1/2:ℝ)*(‖ψ z‖^2-‖z.2‖^2)) :=
    contDiff_const.mul (h₁.sub h₂)
  exact ((hk.add ((smoothedPotential_contDiff μ (mul_pos zero_lt_one hs)).comp hc)).sub
    ((smoothedPotential_contDiff μ zero_lt_one).comp contDiff_fst)).sub hl

end
end ColdStartV13.VisitStackBookSourceSmooth
#print axioms ColdStartV13.VisitStackBookSourceSmooth.fibre_nz
#print axioms ColdStartV13.VisitStackBookSourceSmooth.pair_regular
#print axioms ColdStartV13.VisitStackBookSourceSmooth.root_regular

namespace ColdStartV13.VisitStackPaidLagPacking
open ContinuousLinearMap InnerProductSpace Finset
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackScaledReadIdentity
open ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackScaledReadRows ColdStartV13.VisitStackTapeLagRouting
open scoped BigOperators RealInnerProductSpace
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

export VisitStackPaidRiesz (pairPaid rootPaid pair_test)

theorem root_test (g : (X×X)→L[ℝ]ℝ) (v : X×X) :
    (∑ i : Bool,inner ℝ (rootPaid g i) (takeRead (n:=0) i v))=g v := by
  rw [Fintype.sum_bool]
  have h₀ (k : X→L[ℝ]ℝ) (w : X) : inner ℝ ((toDual ℝ X).symm k) w=k w := by
    rw [←toDual_apply_apply]
    exact congrArg (fun f : X→L[ℝ]ℝ=>f w) ((toDual ℝ X).apply_symm_apply k)
  simp only [rootPaid,takeRead,h₀]
  change g (0,v.2)+g (v.1,0)=g v
  rw [←map_add]
  congr 1
  exact Prod.ext (by simp) (by simp)

def appendMarks {n : ℕ} (m : ReadIdx n→X) (b : Option Bool→X) :
    ReadIdx (n+1)→X := Sum.elim m b

/-- The prefix marking is not charged at the next radius. The actual
scaled observed coordinate pairing splits into its previous prefix
and its genuinely fresh three-coordinate test. -/
theorem append_test {n : ℕ} (P : Program X n) (R : Radii n) {r : ℝ} (hr : 0<r)
    (a b : ℝ) (f : X×(X×X)→X×X) (v : Tape X (n+1))
    (m : ReadIdx n→X) (g : (X×(X×X))→L[ℝ]ℝ) :
    let z := scaleReads (R.append r hr) (read (.block P a b f) v)
    (∑ i,inner ℝ (appendMarks m (pairPaid r g) i) (takeRead i z)) =
      (∑ i,inner ℝ (m i) (takeRead i (scaleReads R (read P v.1))))+
      g (center P v.1,v.2) := by
  intro z
  have hz : z=(scaleReads R (read P v.1),(center P v.1,r • v.2)) := by
    dsimp only [z]
    rw [append_read]
    rfl
  rw [hz]
  change (∑ i : ReadIdx n ⊕ Option Bool,_) =_
  rw [Fintype.sum_sum_type]
  apply congrArg₂ (·+·)
  · rfl
  · calc
      _ = ∑ i : Option Bool,inner ℝ (pairPaid r g i) (VisitStackPaidRiesz.pairCoord i (center P v.1,r • v.2)) := by
        apply Finset.sum_congr rfl
        intro i _
        cases i with
        | none => rfl
        | some b => cases b <;> rfl
      _ = _ := pair_test hr.ne' g (center P v.1,v.2)
end
end ColdStartV13.VisitStackPaidLagPacking
#print axioms ColdStartV13.VisitStackPaidLagPacking.root_test
#print axioms ColdStartV13.VisitStackPaidLagPacking.append_test

namespace ColdStartV13.VisitStackMarkContinuity
open ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitStackLocalLagLift ColdStartV13.VisitStackPaidRiesz
open ColdStartV13.VisitFreshPiola ColdStartV13.VisitFreshOutputEnergy
open scoped ContDiff
noncomputable section
variable {X B : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
local notation "Y" => X×B

/-- Real joint mark is continuous in the observed input and the
unchanged common raw covector. Thus random phase insertions preserve
measurability without taking a measurable choice of proof witness. -/
theorem mark_joint (θ : X→B≃B) (j : Y→ℝ)
    (hF : ContDiff ℝ 2 (fun y : Y=>θ y.1 y.2)) (hJ : ContDiff ℝ 2 j)
    (hD : ∀z,(jac (fun y : Y=>θ y.1 y.2) z).det≠0) :
    Continuous (fun w : Y×(B→L[ℝ]ℝ)=>mark θ j w.1 w.2) := by
  let ψ := fun y : Y=>θ y.1 y.2
  let G := fun y : Y=>liftMap ψ y
  let S := ContinuousLinearMap.snd ℝ X B
  have hG : Continuous G := (liftMap_diff ψ hF hD).continuous
  have hS : Continuous (fun y : Y=>S.comp (G y)-S) :=
    (continuous_const.clm_comp hG).sub continuous_const
  have hd : Continuous (fderiv ℝ j) := hJ.continuous_fderiv (by norm_num)
  change Continuous (fun w : Y×(B→L[ℝ]ℝ)=>
    (fderiv ℝ j w.1).comp (G w.1)+w.2.comp (S.comp (G w.1)-S))
  exact (((hd.comp continuous_fst).clm_comp (hG.comp continuous_fst))).add
    (continuous_snd.clm_comp (hS.comp continuous_fst))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem rootPaid_continuous (i : Bool) :
    Continuous (fun g : (E×E)→L[ℝ]ℝ=>rootPaid g i) := by
  have h (J : E→L[ℝ](E×E)) :
      Continuous (fun g : (E×E)→L[ℝ]ℝ=>(toDual ℝ E).symm (g.comp J)) :=
    (toDual ℝ E).symm.continuous.comp ((ContinuousLinearMap.compL ℝ E (E×E) ℝ).flip J).continuous
  cases i <;> exact h _

theorem pairPaid_continuous (r : ℝ) (i : Option Bool) :
    Continuous (fun g : (E×(E×E))→L[ℝ]ℝ=>pairPaid r g i) := by
  have h (J : E→L[ℝ](E×(E×E))) :
      Continuous (fun g : (E×(E×E))→L[ℝ]ℝ=>(toDual ℝ E).symm (g.comp J)) :=
    (toDual ℝ E).symm.continuous.comp
      ((ContinuousLinearMap.compL ℝ E (E×(E×E)) ℝ).flip J).continuous
  cases i with
  | none => exact h _
  | some b => exact (h _).const_smul _
end
end ColdStartV13.VisitStackMarkContinuity
#print axioms ColdStartV13.VisitStackMarkContinuity.mark_joint

namespace ColdStartV13.VisitStackRawRefRegularity
open MeasureTheory ProbabilityTheory Real
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitStackNativeFibreChart
open ColdStartV13.VisitStackActualReferenceProduct ColdStartV13.VisitStackActualRelativeLog
open ColdStartV13.VisitFreshPullback ColdStartV13.GaussianPosterior ColdStartV13.GaussianConvolution
open ColdStartV13.VisitStackConditionalReference
open private smoothed_eq log_prior from ColdStartV13.VisitFreshJointScore
open private gaussianPDF'_pos from ColdStartV13.VisitFreshPullback
open scoped ContDiff
noncomputable section
variable {d n : ℕ}
local notation "E" => Space d
local notation "T" => Tape E n

theorem inverse_regular {μ : Measure E} {R : Radii n}
    {P : Program E n} {r : ℝ} {c : T≃T} {j : Fin (n+1)→T→ℝ}
    (B : Book μ R P r c j) : ContDiff ℝ 3 c.symm := by
  cases B with
  | root t ht f θ h hf hi =>
    change ContDiff ℝ 3 (fun w : E×E=>(w.1,(θ w.1).symm w.2))
    exact contDiff_fst.prodMk hi
  | @append n R P r c j B hc hr g h hg f θ hθ hf hi =>
    change ContDiff ℝ 3 (fun w : Tape E (n+1)=>(c.symm w.1,(θ (center P w.1)).symm w.2))
    exact (hc.comp contDiff_fst).prodMk
      (hi.comp (((center_smooth P).comp contDiff_fst).prodMk contDiff_snd))

theorem origin_regular : ContDiff ℝ 2 (origin (d:=d) (n:=n)) := by
  induction n with
  | zero => exact contDiff_fst
  | succ n ih => exact ih.comp contDiff_fst

theorem log_gamma_regular : ContDiff ℝ 2 (fun y : T=>Real.log (gammaTape y)) := by
  have h : ContDiff ℝ 2 (fun w : E=>Real.log (gaussianPDF' w)) := by
    simp only [log_prior]
    exact contDiff_const.sub ((contDiff_id.norm_sq (𝕜:=ℝ)).div_const 2)
  induction n with
  | zero => exact h.comp contDiff_snd
  | succ n ih =>
    have hp : ContDiff ℝ 2 (fun w : E×E=>Real.log (gaussianPairPDF w)) := by
      simp only [gaussianPairPDF,Real.log_mul (gaussianPDF'_pos _).ne' (gaussianPDF'_pos _).ne']
      exact (h.comp contDiff_fst).add (h.comp contDiff_snd)
    have he : (fun w : Tape E (n+1)=>Real.log (gammaTape w))=
        fun w : Tape E (n+1)=>Real.log (gammaTape w.1)+Real.log (gaussianPairPDF w.2) := by
      funext w
      change Real.log (gammaTape w.1*gaussianPairPDF w.2)=_
      exact Real.log_mul (gamma_positive w.1).ne'
        (mul_pos (gaussianPDF'_pos w.2.1) (gaussianPDF'_pos w.2.2)).ne'
    rw [he]
    exact (ih.comp contDiff_fst).add (hp.comp contDiff_snd)

/-- Smoothness of the exact raw relative likelihood, for any actual
positive smooth source density in the native chronological tape. -/
theorem raw_relative_regular (μ : Measure E) [IsProbabilityMeasure μ] (f : T→ℝ)
    (hf : ∀y,0<f y) (hF : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (relative f (rawRef μ)) := by
  have he : relative f (rawRef μ)=fun w : T=>
      Real.log (f w)-(-(smoothedPotential μ 1 (origin w))+Real.log (gammaTape w)) := by
    funext w
    have hPos : 0 < prefactor E 1*normalizer μ 1 (origin w) :=
      heat_pos μ (by norm_num) (origin w)
    change Real.log (f w)-Real.log ((prefactor E 1*normalizer μ 1 (origin w))*gammaTape w)=_
    rw [Real.log_mul hPos.ne' (gamma_positive w).ne',smoothed_eq,neg_neg]
  rw [he]
  exact (hF.log (fun w=>(hf w).ne')).sub
    ((((smoothedPotential_contDiff μ (by norm_num : 0<(1:ℝ))).comp origin_regular).neg).add log_gamma_regular)
end
end ColdStartV13.VisitStackRawRefRegularity
#print axioms ColdStartV13.VisitStackRawRefRegularity.inverse_regular
#print axioms ColdStartV13.VisitStackRawRefRegularity.raw_relative_regular
