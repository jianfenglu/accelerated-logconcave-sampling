import ColdStartV13.VisitInitialActualTestedExpectation
import ColdStartV13.VisitCertifiedTimePairColumn
import ColdStartV13.VisitGainNativeSpare
import ColdStartV13.VisitNativeF2CanonicalRejoin

namespace ColdStartV13.VisitInitialPairScoreRejoin
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap WithLp
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitInitialPositionCotangent ColdStartV13.VisitInitialCotangentJets
open ColdStartV13.VisitInitialRawMarkDerivative ColdStartV13.VisitActualNativeMomentumEnergy
open ColdStartV13.VisitFiniteSparePair ColdStartV13.VisitNativePairAdjoints
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitActualPhaseMomentumL2
open ColdStartV13.VisitFullArrayChart ColdStartV13.VisitChartContinuity
open ColdStartV13.VisitLiteralTimeVelocity ColdStartV13.VisitRootMomentumInverse
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitGainNativeSpare ColdStartV13.VisitDensityRatioCalculus ColdStartV13.VisitRawLogPrice
open ColdStartV13.VisitInitialReferencePDE ColdStartV13.VisitNativeTranslatedReference
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitSparePrecisionSpeed
open ColdStartV13.VisitNativeF2CanonicalRejoin (actual_spare_coefficient)
open ColdStartV13.VisitAmbientGainPDE (raw raw_jets mid input_spatial)
open ColdStartV13.VisitComplementDensity ColdStartV13.RelativeDeBruijn
open ColdStartV13.GaussianSobolev (basisDir)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open scoped ENNReal BigOperators RealInnerProductSpace
noncomputable section

theorem actual_coefficient {n : ℕ} (c ζ : Fin n→ℝ)
    (hc : ∑i,(c i)^2≤1/128) (hζ₀ : ∀i,0≤ζ i) (hζ₁ : ∀i,ζ i≤1)
    {p : ℝ} (hp : 10≤p) :
    let b := observedColumn (spareCompletion (reduced c ζ)) (Fin.last n) (precisionGain p)
    coeff c ζ p * (precisionGain p * b (Fin.last n)) = 1 := by
  intro b
  have hMass : ∑i,(reduced c ζ i)^2≤1/128 := (reduced_mass c ζ hζ₀ hζ₁).trans hc
  obtain ⟨hβ,hβlo,_⟩ := precisionGain_bounds hp
  have hr : 0<(precisionGain p)^2-∑i,(reduced c ζ i)^2 := by linarith
  have hb : b (Fin.last n)=√((precisionGain p)^2-∑i,(reduced c ζ i)^2)/precisionGain p := by
    unfold b
    rw [actual_spare_coefficient (reduced c ζ) hMass hp]
    unfold spareVariance precisionGain
    rw [Real.sq_sqrt (by positivity : 0≤p/(1+p))]
  have hb' : precisionGain p*b (Fin.last n)=√((precisionGain p)^2-∑i,(reduced c ζ i)^2) := by
    rw [mul_comm,hb,div_mul_cancel₀ _ hβ.ne']
  rw [hb',coeff,inv_mul_cancel₀ (Real.sqrt_pos.mpr hr).ne']

/-- The tested position and momentum in the strict time column are the
same pointwise scores on the actual meaning of (X,A′), after change of
variables through its own initial chart. -/
theorem pair_on_raw {d n : ℕ} (P : Measure (Space d)) [IsProbabilityMeasure P]
    (R : Space d→L[ℝ]ArraySpace (n+1) d) (t : ℝ) (ht : 0<1-t^2)
    (k : Joint (Space d)→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀ y,0<k y)
    {p : ℝ} (hp : 0<precisionGain p) (b : Fin (n+1)→ℝ) (α : ℝ)
    (hα : α*(precisionGain p*b (Fin.last n))=1)
    (f : State d (n+1)→ℝ) (hf : RatioTwo f)
    (hsame : densityLaw (vol d (n+1)) f=densityLaw (vol d (n+1)) (raw k b))
    (C : State d (n+1)≃State d (n+1)) (hC : ContDiff ℝ 3 C) (hI : ContDiff ℝ 3 C.symm)
    (hR : ∀v,R.adjoint (atom (Fin.last n) v).2=0)
    (hS : ∀y,peek (Fin.last n) (C y)=peek (Fin.last n) y)
    (hShift : ∀ y v,C (y+atom (Fin.last n) v)=C y+atom (Fin.last n) v)
    (y : State d (n+1)) :
    let L := fun x=>Real.log (obs C f x)-Real.log (rdens P R t x)
    (∀ i : Fin d, (VisitFiniteSparePair.U L (C y)) i =
      posScore (obs C (raw k b)) (rdens P R t) (C y) (basisDir i)) ∧
    Z L α (C y)=rawZ k p b y := by
  intro L
  have hraw := raw_jets k hk hkP b
  let V := vol d (n+1)
  let : V.IsAddHaarMeasure := by dsimp [V,vol]; infer_instance
  have hEq : f=raw k b := density_unique V f _ hf.smooth.continuous hraw.1.continuous
    (fun z=>(hf.pos z).le) (fun z=>(hraw.2 z).le) hsame
  have hobs := positive_C2_density_of_chart V C hC hI f hf.smooth hf.pos
  have hRef := reference_density P ht (t • R.adjoint)
  have hDiff : Differentiable ℝ (Real.log ∘ obs C f) :=
    (hobs.2.1.log (fun z=>(hobs.2.2 z).ne')).differentiable (by norm_num)
  have hDiffR : Differentiable ℝ (Real.log ∘ rdens P R t) :=
    (hRef.2.1.log (fun z=>(hRef.2.2 z).ne')).differentiable (by norm_num)
  have hDir (x v : State d (n+1)) : dir L v x =
      fderiv ℝ (Real.log ∘ obs C f) x v-fderiv ℝ (Real.log ∘ rdens P R t) x v := by
    unfold dir L
    exact congrArg (fun D : State d (n+1)→L[ℝ]ℝ=>D v)
      (((hDiff x).hasFDerivAt.sub (hDiffR x).hasFDerivAt).fderiv)
  constructor
  · intro i
    change dir L (Xdir n i) (C y)=_
    rw [hDir,←hEq]
    rfl
  · have hr (v : Space d) : (t • R.adjoint : ArraySpace (n+1) d→L[ℝ]Space d)
        (atom (Fin.last n) v).2=0 := by simp [hR]
    have hLog : L=fun x=>Real.log (obs C (raw k b) x / ref P (1-t^2) (t • R.adjoint) x) := by
      funext x
      have hp₁ : 0<obs C f x := hobs.2.2 x
      have hp₂ : obs C (raw k b) x≠0 := by rw [←hEq]; exact hp₁.ne'
      rw [Real.log_div hp₂ (hRef.2.2 x).ne']
      simp only [L,rdens,hEq]
    have hb : b (Fin.last n)≠0 := by
      intro h
      simp [h] at hα
    have hM (v : Space d) : ⟪rawZ k p b y,v⟫_ℝ =
        (precisionGain p)⁻¹ * ⟪momentum k b y,v⟫_ℝ := by
      rw [rawZ,vec]
      change (toDual ℝ (Space d) ((toDual ℝ (Space d)).symm _)) v=_
      rw [(toDual ℝ (Space d)).apply_symm_apply]
      change (precisionGain p)⁻¹ * fderiv ℝ (fun z=>mid k (y.1,z)) ((lift b).adjoint y.2) v = _
      rw [momentum,←inner_gradient_left]
    ext i
    change dir L (α • Sdir n i) (C y) = rawZ k p b y i
    have h1 := VisitGainNativeSpare.score P ht (t • R.adjoint) k hk hkP b C hC hI
      (Fin.last n) hr hS hShift y (basisDir i)
    dsimp only at h1
    have hs : Sdir n i=atom (Fin.last n) (basisDir i) := rfl
    have hh : α*b (Fin.last n)=(precisionGain p)⁻¹ := by
      rw [←one_div]
      apply (eq_div_iff hp.ne').2
      calc
        α*b (Fin.last n)*precisionGain p = α*(precisionGain p*b (Fin.last n)) := by ring
        _ = 1 := hα
    have ht' : ⟪rawZ k p b y,basisDir i⟫_ℝ=rawZ k p b y i := by
      simp [basisDir,EuclideanSpace.inner_single_right]
    have hscale : dir L (α • atom (Fin.last n) (basisDir i)) (C y)=
        α*dir L (atom (Fin.last n) (basisDir i)) (C y) := by simp [dir,smul_eq_mul]
    rw [←ht',hM,hs,hscale,hLog,h1,←mul_assoc,hh]

/-- The exact actual initial chart changes only the root row; even
its pointwise translated argument leaves the literal last row fixed.
Both conditions of the spare-score identity follow from this one
finite-array coordinate identity, without changing the chart. -/
theorem root_spare_geometry {m n d : ℕ} {q L : ℝ} (F : Frame m q L (Space d))
    (hm : 1≤m) (hn : 0<n) (t : ℝ) (C : State d (n+1)≃State d (n+1))
    (hC : ∀y,C y=chartT F hm (lift (basis (0:Fin (n+1)))) (t,y)) :
    let R := lift (d:=d) (basis (0:Fin (n+1)))
    (∀v,R.adjoint (atom (Fin.last n) v).2=0) ∧
    (∀y,peek (Fin.last n) (C y)=peek (Fin.last n) y) ∧
    (∀ y v,C (y+atom (Fin.last n) v)=C y+atom (Fin.last n) v) := by
  intro R
  have hne : (0:Fin (n+1))≠Fin.last n := by
    intro h
    have h' := congrArg Fin.val h
    change 0=n at h'
    omega
  have hR (v : Space d) : R.adjoint (atom (Fin.last n) v).2=0 := by
    change (lift (basis (0:Fin (n+1)))).adjoint (atom (Fin.last n) v).2=0
    rw [read_atom]
    simp [basis,Ne.symm hne]
  have hPeek (v : Space d) : readBlock (Fin.last n) (R v)=0 := by
    ext i
    change (lift (basis (0:Fin (n+1))) v) (Fin.last n,i)=0
    rw [lift_apply]
    simp [basis,Ne.symm hne]
  refine ⟨hR,?_,?_⟩
  · intro y
    rw [hC]
    change readBlock (Fin.last n)
      (y.2+R (initialMomentumAt F hm ((2*t,y.1),R.adjoint y.2)-R.adjoint y.2))=_
    rw [map_add,hPeek,add_zero]
    rfl
  · intro y v
    rw [hC,hC]
    apply Prod.ext
    · rfl
    · change y.2+(atom (Fin.last n) v).2+R
          (initialMomentumAt F hm ((2*t,y.1+0),R.adjoint (y.2+(atom (Fin.last n) v).2))-
            R.adjoint (y.2+(atom (Fin.last n) v).2)) =
        y.2+R (initialMomentumAt F hm ((2*t,y.1),R.adjoint y.2)-R.adjoint y.2)+(atom (Fin.last n) v).2
      rw [map_add,hR,add_zero,add_zero]
      abel

#print axioms root_spare_geometry
#print axioms actual_coefficient
#print axioms pair_on_raw
end
end ColdStartV13.VisitInitialPairScoreRejoin
