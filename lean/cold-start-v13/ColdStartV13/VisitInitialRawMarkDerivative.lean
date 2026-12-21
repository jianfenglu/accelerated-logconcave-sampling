import ColdStartV13.VisitInitialSignedNeumann
import ColdStartV13.VisitActualScheduledMomentumEnergy
import ColdStartV13.VisitAmbientGainPDE

namespace ColdStartV13.VisitInitialRawMarkDerivative
open MeasureTheory ProbabilityTheory Filter WithLp Set ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.VisitComplementCoordinates ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitInitialSignedNeumann
open ColdStartV13.VisitActualNativeMomentumEnergy ColdStartV13.VisitActualPhaseMomentumL2
open ColdStartV13.VisitAmbientGainPDE (mid)
open ColdStartV13.VisitFullMomentumHeatScore ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitActualMovingGainLikelihood ColdStartV13.VisitActualMixedGainTape
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.ComparisonTableTree ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.VisitController ColdStartV13.VisitActualMixedArrayDensity
open ColdStartV13.VisitActualPositionSourceLaw
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open scoped ContDiff ENNReal ProbabilityTheory RealInnerProductSpace
noncomputable section
variable {d m : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace m d
local notation "S" => State d m
local notation "J" => Joint X
local notation "β" => precisionGain

def vec (k : J→ℝ) (p : ℝ) (x : X×X) : X :=
  (toDual ℝ X).symm (score k p x)

def rawZ (k : J→ℝ) (p : ℝ) (b : Fin m→ℝ) (y : S) : X :=
  vec k p (rawRead b y)

def qJoint (k : J→ℝ) (p : ℝ) (z : X×X) : X→L[ℝ]X :=
  (β p)⁻¹ • fderiv ℝ (fun v=>vec k p (z.1,v)) z.2

theorem vec_smooth (k : J→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀ x,0<k x) (p : ℝ) :
    ContDiff ℝ 1 (vec k p) := by
  let T := (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm
  have hf : ContDiff ℝ 2 (mid k) := (hk.log (fun x=>(hkP x).ne')).comp T.contDiff
  let D := (compL ℝ X (X×X) ℝ).flip (inr ℝ X X)
  have hD (a : X×X) : fderiv ℝ (fun y=>mid k (a.1,y)) a.2=D (fderiv ℝ (mid k) a) := by
    have h := ((hf.differentiable (by norm_num) a).hasFDerivAt.comp a.2
      (hasFDerivAt_prodMk_right (𝕜:=ℝ) a.1 a.2)).fderiv
    change fderiv ℝ (fun y : X=>mid k (a.1,y)) a.2=(fderiv ℝ (mid k) a).comp (inr ℝ X X) at h
    exact h
  have h : vec k p=fun a=>(toDual ℝ X).symm ((β p)⁻¹ • D (fderiv ℝ (mid k) a)) := by
    funext a
    rw [vec,score,hD]
  rw [h]
  exact (toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
    ((D.contDiff.comp (hf.fderiv_right (m:=1) (by norm_num))).const_smul ((β p)⁻¹ : ℝ))

theorem raw_smooth (k : J→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀ x,0<k x)
    (p : ℝ) (b : Fin m→ℝ) : ContDiff ℝ 1 (rawZ k p b) :=
  (vec_smooth k hk hkP p).comp
    (contDiff_fst.prodMk ((lift b).adjoint.contDiff.comp contDiff_snd))

/-- The read of an actual input block in the physical normalized column. -/
theorem raw_read_dir (b : Fin m→ℝ) (j : Fin m) (v : X) :
    (lift b).adjoint (lift (basis j) v) = b j • v := by
  ext i
  rw [adjoint_apply_coord]
  simp only [lift_apply,basis,ite_mul,one_mul,zero_mul,mul_ite,mul_zero]
  change (∑ x,if x=j then b x*v i else 0)=b j*v i
  simp

/-- Real spatial derivative of the true uncharted normalized mark.
The row coefficient βb_j is literal; no Gaussian regression price is used. -/
theorem derivative (k : J→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀ x,0<k x)
    {p : ℝ} (hp : 0<β p) (b : Fin m→ℝ) (j : Fin m) (y : S) (v : X) :
    fderiv ℝ (rawZ k p b) y (0,lift (basis j) v) =
      (β p*b j) • (qJoint k p (rawRead b y) v) := by
  let T : S→L[ℝ](X×X) :=
    (fst ℝ X A).prod ((lift b).adjoint.comp (snd ℝ X A))
  have hζ := vec_smooth k hk hkP p
  have h1 := ((((hζ.differentiable_one (T y)).hasFDerivAt).comp y T.hasFDerivAt).fderiv)
  change fderiv ℝ (rawZ k p b) y=(fderiv ℝ (vec k p) (T y)).comp T at h1
  have h2 := (((hζ.differentiable_one (T y)).hasFDerivAt).comp
    (T y).2 (hasFDerivAt_prodMk_right (𝕜:=ℝ) (T y).1 (T y).2)).fderiv
  change fderiv ℝ (fun a : X=>vec k p ((T y).1,a)) (T y).2 =
    (fderiv ℝ (vec k p) (T y)).comp (inr ℝ X X) at h2
  rw [h1]
  change fderiv ℝ (vec k p) (T y) (0,(lift b).adjoint (lift (basis j) v)) =
    (β p*b j) • ((β p)⁻¹ • fderiv ℝ (fun a : X=>vec k p ((T y).1,a)) (T y).2 v)
  rw [raw_read_dir,h2]
  change fderiv ℝ (vec k p) (T y) (0,b j • v) =
    (β p*b j) • ((β p)⁻¹ • fderiv ℝ (vec k p) (T y) (0,v))
  rw [show ((0:X),b j • v)=b j • ((0:X),v) by simp,map_smul,smul_smul]
  rw [show β p*b j*(β p)⁻¹=b j by field_simp [hp.ne']]

theorem conditional_q (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (k : J→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀ x,0<k x)
    {p : ℝ} (hp : 10≤p)
    (hK : (momentumObservedLaw Λ (β p) (√(1-(β p)^2))).map (WithLp.toLp 2)
      =densityLaw (stdGaussian J) k) :
    ∀ᵐ x ∂Λ.fst,∀ v,qJoint k p (x,v)=sourceQ Λ p (x,v) := by
  filter_upwards [fibre_score Λ hp k hk hkP hK] with x hx
  have he : (fun v=>vec k p (x,v)) =
      fun v=>(toDual ℝ X).symm (normalizedMomentumScore (Λ.condKernel x) p v) :=
    funext (fun v=>congrArg (toDual ℝ X).symm (hx v))
  intro v
  simp only [qJoint,sourceQ,he]

/-- Exact D_Z z on the original padded and tagged input, with one
retained likelihood tied to the actual phase and the complete raw law.
No extra condition on score or derivative, and no invented geometric
lift between the root tape and any alternative phase. -/
theorem actual {grid rows : ℕ} {q L : ℝ}
    (F : Frame rows q L X) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (jstep : ℕ)
    (H nw time : ℕ) (hg : 1≤grid) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge grid)) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length→ℝ)
    (hζ₀ : ∀j,0≤ζ j) (hζ₁ : ∀j,ζ j≤1) {p : ℝ} (hp : 10≤p) :
    let n := (paddedRows grid H nw g₁ g₂).length
    let Λ := phaseLaw F depth ξ history (jstep+1)
    let b := observedColumn (spareCompletion (reduced (paddedCoeff grid H nw g₁ g₂) ζ))
      (Fin.last n) (β p)
    let μ := rawLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ p
    let η := β p*b 0
    ∃ k : J→ℝ, ContDiff ℝ 2 k ∧ (∀ y,0<k y) ∧
      (momentumObservedLaw Λ (β p) (√(1-(β p)^2))).map (WithLp.toLp 2)
        =densityLaw (stdGaussian J) k ∧
      μ=densityLaw ((stdGaussian X).prod (stdGaussian (ArraySpace (n+1) d)))
        (fun y=>k (WithLp.toLp 2 (rawRead b y))) ∧
      ContDiff ℝ 1 (rawZ k p b) ∧
      letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
      ∀ᵐ y ∂μ,∀ v,
        fderiv ℝ (rawZ k p b) y (0,lift (basis (0 : Fin (n+1))) v) =
          η • (sourceQ Λ p (rawRead b y) v) := by
  intro n Λ b μ η
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
  obtain ⟨k,hk,hkP,hK,hR⟩ := actual_uniform_gain_likelihood (grid:=grid) F depth hξ history jstep hp
  have hRaw : μ=densityLaw ((stdGaussian X).prod (stdGaussian (ArraySpace (n+1) d)))
      (fun y=>k (WithLp.toLp 2 (rawRead b y))) :=
    hR H nw time hg g₁ g₂ paths hpaths ζ hζ₀ hζ₁
  have hb : (lift (d:=d) b).adjoint.comp (lift b)=ContinuousLinearMap.id ℝ X :=
    actual_mixed_observed_isometry (d:=d) H nw hg g₁ g₂ ζ hζ₀ hζ₁ hp
  have hRead := mapped_raw b hb Λ μ (β p) k hk.continuous.measurable hK hRaw
  obtain ⟨hβ,_,hβsq⟩ := precisionGain_bounds hp
  have hβ₁ : β p≤1 := (sq_le_sq₀ hβ.le zero_le_one).mp (by simpa using hβsq)
  have hX : μ.map (Prod.fst : State d (n+1)→X)=Λ.fst := by
    change μ.map ((Prod.fst : X×X→X) ∘ rawRead b)=Λ.fst
    rw [←Measure.map_map measurable_fst (rawRead_meas b),hRead,actual_observed_cond Λ hβ hβ₁]
    exact Measure.fst_compProd _ _
  have ha := conditional_q Λ k hk hkP hp hK
  rw [←hX] at ha
  refine ⟨k,hk,hkP,hK,hRaw,raw_smooth k hk hkP p b,?_⟩
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable ha] with y hy
  intro v
  rw [derivative k hk hkP hβ b 0 y v]
  change η • (qJoint k p (y.1,(lift b).adjoint y.2) v) =
    η • (sourceQ Λ p (y.1,(lift b).adjoint y.2) v)
  rw [hy]

#print axioms raw_read_dir
#print axioms derivative
#print axioms conditional_q
#print axioms actual
end
end ColdStartV13.VisitInitialRawMarkDerivative
