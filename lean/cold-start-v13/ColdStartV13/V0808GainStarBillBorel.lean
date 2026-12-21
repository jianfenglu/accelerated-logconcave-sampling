import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainStarCovariance
import ColdStartV13.V0808GainStarPairedMarkPrice
import ColdStartV13.V0808BorelSpatialJets
import ColdStartV13.V0808MixedT4NativeDensityBorelCore
import ColdStartV13.VisitLiteralColumnVelocity

/-! Borel score and mark families on the same ambient Haar coordinates. -/
namespace ColdStartV13.V0808GainStarBillBorel
open MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open VisitArrayConditioning VisitNativeAncestralDensity
open VisitLiteralColumnVelocity (liftColumnCLM)
open VisitActualAngularMixed (Z correction correction_literal arrayJac)
open VisitAmbientGainPDE (mid raw raw_jets)
open VisitNativeTranslatedReference (ref reference_density)
open VisitChartContinuity (obs)
open VisitJointPhaseWhite (Joint)
open VisitNativeArrayBilinear (G B)
open VisitPositionMixedScore (siteGradient momScore momScore_smooth momScore_eq_gradient)
open VisitRelativeScoreSlots (right)
open VisitNativeTraceRead (atom)
open VisitActualMatrixAdjoint (std)
open VisitActualNativeMomentumEnergy (rawRead)
open scoped ENNReal ContDiff Gradient RealInnerProductSpace BigOperators
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "Y" => X×X
local notation "S" => State d n
local notation "A" => ArraySpace n d

private theorem applied {T E F : Type*} [MeasurableSpace T]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace (E→L[ℝ]F)] [BorelSpace (E→L[ℝ]F)] [SecondCountableTopology (E→L[ℝ]F)]
    (f : T→E→L[ℝ]F) (g : T→E) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x=>f x (g x)) :=
  (continuous_fst.clm_apply continuous_snd).measurable.comp (hf.prodMk hg)


/-- Evaluate through a finite basis, so elaboration never has to find a
second-countable topology on a space of ambient array operators. -/
private theorem applied_finite {T U F : Type*} [MeasurableSpace T]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U] [BorelSpace U]
    [FiniteDimensional ℝ U]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F]
    [MeasurableSpace (U→L[ℝ]F)] [BorelSpace (U→L[ℝ]F)]
    (f : T→U→L[ℝ]F) (g : T→U) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun q=>f q (g q)) := by
  let B := Module.finBasis ℝ U
  have hEq : (fun q=>f q (g q)) =
      (fun q=>∑j,B.repr (g q) j • f q (B j)) := by
    funext q
    calc
      f q (g q) = f q (∑j,B.repr (g q) j • B j) :=
        congrArg (fun x=>f q x) (B.sum_repr (g q)).symm
      _ = _ := by simp only [map_sum,map_smul]
  rw [hEq]
  refine Finset.measurable_sum _ (fun j _=>?_ )
  have hj : Measurable (fun q=>B.repr (g q) j) := by
    let C := (B.coord j).toContinuousLinearMap
    have hC : (fun q=>C (g q)) = (fun q=>B.repr (g q) j) := by
      funext q
      change B.coord j (g q) = _
      rw [Module.Basis.coord_apply]
    rw [←hC]
    exact C.continuous.measurable.comp hg
  have hv : Measurable (fun q=>f q (B j)) :=
    (ContinuousLinearMap.apply ℝ F (B j)).continuous.measurable.comp hf
  exact hj.smul hv


private theorem column_meas {T : Type*} [MeasurableSpace T]
    [MeasurableSpace (X→L[ℝ]A)] [BorelSpace (X→L[ℝ]A)]
    (b : T→Fin n→ℝ) (mb : ∀i,Measurable (fun q=>b q i)) :
    Measurable (fun q=>lift (d:=d) (b q)) := by
  change Measurable ((liftColumnCLM n d) ∘ b)
  exact (liftColumnCLM n d).continuous.measurable.comp (Measurable.of_eval mb)

private theorem adjoint_column {T : Type*} [MeasurableSpace T]
    [MeasurableSpace (X→L[ℝ]A)] [BorelSpace (X→L[ℝ]A)]
    [MeasurableSpace (A→L[ℝ]X)] [BorelSpace (A→L[ℝ]X)]
    (b : T→Fin n→ℝ) (mb : ∀i,Measurable (fun q=>b q i)) :
    Measurable (fun q=>(lift (d:=d) (b q)).adjoint) := by
  let adj : (X→L[ℝ]A) ≃ₗᵢ[ℝ] (A→L[ℝ]X) := ContinuousLinearMap.adjoint
  exact adj.continuous.measurable.comp (column_meas (d:=d) b mb)

set_option maxHeartbeats 600000 in
private theorem inverse_read_meas {T : Type*} [MeasurableSpace T]
    (E : S≃S) (hI : Continuous E.symm)
    (b : T→Fin n→ℝ) (mb : ∀i,Measurable (fun q=>b q i)) :
    Measurable (fun q : T×S=>rawRead (b q.1) (E.symm q.2)) := by
  let : MeasurableSpace (X→L[ℝ]A) := borel _
  let : BorelSpace (X→L[ℝ]A) := ⟨rfl⟩
  let : MeasurableSpace (A→L[ℝ]X) := borel _
  let : BorelSpace (A→L[ℝ]X) := ⟨rfl⟩
  let ia (q : T×S) : S := E.symm q.2
  let ab (q : T×S) : A→L[ℝ]X := (lift (b q.1)).adjoint
  have mi : Measurable ia := hI.measurable.comp measurable_snd
  have ma : Measurable ab := (adjoint_column (d:=d) b mb).comp measurable_fst
  have m2 : Measurable (fun q : T×S=>ab q (ia q).2) :=
    applied ab (fun q=>(ia q).2) ma mi.snd
  change Measurable (fun q : T×S=>((ia q).1,ab q (ia q).2))
  exact mi.fst.prodMk m2

set_option maxHeartbeats 650000 in
private theorem mid_derivative {T : Type*} [MeasurableSpace T]
    [MeasurableSpace (Y→L[ℝ]ℝ)] [BorelSpace (Y→L[ℝ]ℝ)]
    (k₀ : T→Joint X→ℝ) (mk : Measurable k₀.uncurry)
    (hk : ∀q,ContDiff ℝ 2 (k₀ q) ∧ ∀x,0<k₀ q x) :
    Measurable (fun z : T×Y=>fderiv ℝ (mid (k₀ z.1)) z.2) ∧
      ∀q,Differentiable ℝ (mid (k₀ q)) := by
  let toJ : Y≃L[ℝ]Joint X := (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm
  have mJ : Measurable (fun z : T×Y=>(z.1,toJ z.2)) :=
    measurable_fst.prodMk (toJ.continuous.measurable.comp measurable_snd)
  have mMid : Measurable (fun z : T×Y=>mid (k₀ z.1) z.2) := (mk.comp mJ).log
  have dMid (q : T) : Differentiable ℝ (mid (k₀ q)) :=
    (((hk q).1.log (fun y=>((hk q).2 y).ne')).comp toJ.contDiff).differentiable (by norm_num)
  exact ⟨V0808BorelSpatialJets.fderiv_joint (fun q=>mid (k₀ q)) mMid dMid,dMid⟩

set_option maxHeartbeats 650000 in
private theorem old_position_score {T : Type*} [MeasurableSpace T]
    [MeasurableSpace (Y→L[ℝ]ℝ)] [BorelSpace (Y→L[ℝ]ℝ)]
    (J : X→ℝ) (hJ : ContDiff ℝ 2 J) (k₀ : T→Joint X→ℝ)
    (mD : Measurable (fun z : T×Y=>fderiv ℝ (mid (k₀ z.1)) z.2)) :
    Measurable (fun z : T×Y=>VisitTerminalRoughSelectedFisher.score (k₀ z.1) J z.2) := by
  let mpos : (Y→L[ℝ]ℝ)→L[ℝ]X :=
    ((toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
      ((compL ℝ X Y ℝ).flip (inl ℝ X X))
  let pos (z : T×Y) : X := mpos (fderiv ℝ (mid (k₀ z.1)) z.2)
  let src (z : T×Y) : X := z.2.1
  have mPos : Measurable pos := mpos.continuous.measurable.comp mD
  have mSrc : Measurable src := measurable_snd.fst
  have gJ : Continuous (gradient J) :=
    (toDual ℝ X).symm.continuous.comp (hJ.continuous_fderiv (by norm_num))
  have hScore : (fun z : T×Y=>VisitTerminalRoughSelectedFisher.score (k₀ z.1) J z.2) =
      (fun z : T×Y=>pos z-src z+gradient J (src z)) := by
    funext z
    rfl
  rw [hScore]
  exact (mPos.sub mSrc).add (gJ.measurable.comp mSrc)

/-- Pull a measured field back along the same raw inverse-chart read. -/
private theorem read_pullback_meas {T F : Type*} [MeasurableSpace T] [MeasurableSpace F]
    (E : S≃S) (b : T→Fin n→ℝ)
    (mRead : Measurable (fun q : T×S=>rawRead (b q.1) (E.symm q.2)))
    (f : T→Y→F) (mf : Measurable f.uncurry) :
    Measurable (fun q : T×S=>f q.1 (rawRead (b q.1) (E.symm q.2))) := by
  let re (q : T×S) : T×Y := (q.1,rawRead (b q.1) (E.symm q.2))
  have mr : Measurable re := measurable_fst.prodMk mRead
  exact mf.comp mr

private theorem momentum_read_eq (E : S≃S) (c : Fin n→ℝ) (k : Joint X→ℝ) (y : S)
    (h : DifferentiableAt ℝ (mid k) (rawRead c (E.symm y))) :
    Z k c E y = momScore (mid k) (rawRead c (E.symm y)) := by
  rw [momScore_eq_gradient (mid k) (rawRead c (E.symm y)) h]; rfl

private theorem old_momentum_score {T : Type*} [MeasurableSpace T]
    [MeasurableSpace (Y→L[ℝ]ℝ)] [BorelSpace (Y→L[ℝ]ℝ)]
    (k₀ : T→Joint X→ℝ)
    (mD : Measurable (fun z : T×Y=>fderiv ℝ (mid (k₀ z.1)) z.2)) :
    Measurable (fun z : T×Y=>momScore (mid (k₀ z.1)) z.2) :=
  (siteGradient right : (Y→L[ℝ]ℝ)→L[ℝ]X).continuous.measurable.comp mD

private theorem old_momentum_transport {T : Type*} [MeasurableSpace T]
    (E : S≃S) (b : T→Fin n→ℝ)
    (mRead : Measurable (fun q : T×S=>rawRead (b q.1) (E.symm q.2)))
    (k₀ : T→Joint X→ℝ)
    (mMom : Measurable (fun q : T×Y=>momScore (mid (k₀ q.1)) q.2))
    (hD : ∀q,Differentiable ℝ (mid (k₀ q))) :
    Measurable (fun q : T×S=>Z (k₀ q.1) (b q.1) E q.2) := by
  have hMom : (fun q : T×S=>Z (k₀ q.1) (b q.1) E q.2) =
      (fun q : T×S=>momScore (mid (k₀ q.1)) (rawRead (b q.1) (E.symm q.2))) := by
    funext q
    exact momentum_read_eq E (b q.1) (k₀ q.1) q.2 (hD q.1 (rawRead (b q.1) (E.symm q.2)))
  rw [hMom]
  exact read_pullback_meas (T:=T) (F:=X) E b mRead (fun q=>momScore (mid (k₀ q))) mMom

set_option maxHeartbeats 650000 in
private theorem log_derivative {T : Type*} [MeasurableSpace T]
    [MeasurableSpace (S→L[ℝ]ℝ)] [BorelSpace (S→L[ℝ]ℝ)]
    (P : Measure X) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r)
    (D : A→L[ℝ]X) (E : S≃S) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (k₀ : T→Joint X→ℝ) (b : T→Fin n→ℝ)
    (hk : ∀q,ContDiff ℝ 2 (k₀ q) ∧ ∀x,0<k₀ q x)
    (mF : Measurable (fun z : T×S=>obs E (raw (k₀ z.1) (b z.1)) z.2)) :
    Measurable (fun z : T×S=>fderiv ℝ
      (fun y=>Real.log (obs E (raw (k₀ z.1) (b z.1)) y/ref P r D y)) z.2) := by
  let L (q : T) (y : S) : ℝ := Real.log (obs E (raw (k₀ q) (b q)) y/ref P r D y)
  have hRef := (reference_density P hr D).2
  have mL : Measurable L.uncurry := (mF.div (hRef.1.continuous.measurable.comp measurable_snd)).log
  let v₀ := vol d n
  let : v₀.IsAddHaarMeasure := by unfold v₀ vol; infer_instance
  have cL (q : T) : ContDiff ℝ 2 (L q) := by
    obtain ⟨hc,hP⟩ := hk q
    obtain ⟨hR,hRp⟩ := raw_jets _ hc hP (b q)
    have hF := (VisitFullArrayChart.positive_C2_density_of_chart v₀ E hE hI _ hR hRp).2
    exact (hF.1.div hRef.1 (fun y=>(hRef.2 y).ne')).log
      (fun y=>(div_pos (hF.2 y) (hRef.2 y)).ne')
  exact V0808BorelSpatialJets.fderiv_joint L mL (fun q=>(cL q).differentiable (by norm_num))

private def arrayCut : (S→L[ℝ]S)→L[ℝ](A→L[ℝ]A) :=
  ((compL ℝ A S A) (snd ℝ X A)).comp ((compL ℝ A S S).flip (inr ℝ X A))

set_option maxHeartbeats 650000 in
private theorem paired_square {T : Type*} [MeasurableSpace T]
    (E : S≃S) (hE : ContDiff ℝ 2 E) (hI : Continuous E.symm)
    (Ri : A→L[ℝ]A) (β : T→ℝ) (mβ : Measurable β)
    (b t : T→Fin n→ℝ) (mb : ∀i,Measurable (fun q=>b q i)) (mt : ∀i,Measurable (fun q=>t q i))
    (k₀ : T→Joint X→ℝ) (H : T→S→A) (mH : Measurable H.uncurry)
    (mZZ : Measurable (fun q : T×S=>Z (k₀ q.1) (b q.1) E q.2)) :
    let W := fun q=>correction (k₀ q) (b q) (t q) E
    let u := fun q y=>β q • ((lift (b q)).adjoint (W q y)+(lift (t q)).adjoint (H q y))
    Measurable (fun q : T×S=>ENNReal.ofReal (‖u q.1 q.2‖^2+‖Ri (H q.1 q.2)‖^2)) := by
  intro W u
  let : MeasurableSpace (X→L[ℝ]A) := borel _
  let : BorelSpace (X→L[ℝ]A) := ⟨rfl⟩
  let : MeasurableSpace (A→L[ℝ]X) := borel _
  let : BorelSpace (A→L[ℝ]X) := ⟨rfl⟩
  let : MeasurableSpace (A→L[ℝ]A) := borel _
  let : BorelSpace (A→L[ℝ]A) := ⟨rfl⟩
  let gap (y : S) : A→L[ℝ]A := arrayJac E (E.symm y)-ContinuousLinearMap.id ℝ A
  have cGap : Continuous gap :=
    ((arrayCut (d:=d) (n:=n)).continuous.comp ((hE.continuous_fderiv (by norm_num)).comp hI)).sub
      continuous_const
  let ct (q : T×S) : X→L[ℝ]A := lift (t q.1)
  have mc : Measurable ct := (column_meas (d:=d) t mt).comp measurable_fst
  let dz (q : T×S) : A := ct q (Z (k₀ q.1) (b q.1) E q.2)
  have mdz : Measurable dz :=
    applied (T:=T×S) (E:=X) (F:=A) ct
      (fun q : T×S=>Z (k₀ q.1) (b q.1) E q.2) mc mZZ
  have mGap : Measurable (fun q : T×S=>gap q.2) := cGap.measurable.comp measurable_snd
  have mW : Measurable W.uncurry := by
    have hW : W.uncurry = (fun q : T×S=>gap q.2 (dz q)) := by
      funext q
      exact correction_literal (k₀ q.1) (b q.1) (t q.1) E q.2
    rw [hW]
    exact applied_finite (T:=T×S) (U:=A) (F:=A) (fun q=>gap q.2) dz mGap mdz
  have mbW : Measurable (fun q : T×S=>(lift (b q.1)).adjoint (W q.1 q.2)) :=
    applied_finite (T:=T×S) (U:=A) (F:=X) (fun q=>(lift (b q.1)).adjoint) W.uncurry
      ((adjoint_column (d:=d) b mb).comp measurable_fst) mW
  have mtH : Measurable (fun q : T×S=>(lift (t q.1)).adjoint (H q.1 q.2)) :=
    applied_finite (T:=T×S) (U:=A) (F:=X) (fun q=>(lift (t q.1)).adjoint) H.uncurry
      ((adjoint_column (d:=d) t mt).comp measurable_fst) mH
  have mu : Measurable u.uncurry := (mβ.comp measurable_fst).smul (mbW.add mtH)
  have mRH : Measurable (fun q : T×S=>Ri (H q.1 q.2)) := Ri.continuous.measurable.comp mH
  exact ((mu.norm.pow_const 2).add (mRH.norm.pow_const 2)).ennreal_ofReal

set_option maxHeartbeats 850000 in
/-- The varying fields needed by the pair budget. No conditional
density is chosen jointly in the parameters. -/
theorem ambient {T : Type*} [MeasurableSpace T] (P : Measure X) [IsProbabilityMeasure P]
    {r : ℝ} (hr : 0<r) (J : X→ℝ) (hJ : ContDiff ℝ 2 J)
    (D : A→L[ℝ]X) (E : S≃S) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (Ri : A→L[ℝ]A)
    (k : ℝ→Joint X→ℝ) (hk : Measurable k.uncurry)
    (hK : ∀p,10≤p→ContDiff ℝ 2 (k p) ∧ ∀x,0<k p x)
    (p : T→ℝ) (mp : Measurable p) (hp : ∀q,10≤p q)
    (β : T→ℝ) (mβ : Measurable β)
    (b t : T→Fin n→ℝ) (mb : ∀i,Measurable (fun q=>b q i)) (mt : ∀i,Measurable (fun q=>t q i)) :
    let f := fun q y=>obs E (raw (k (p q)) (b q)) y
    let z := fun q y=>(β q)⁻¹ • Z (k (p q)) (b q) E y
    let L := fun q (y : S)=>Real.log (f q y/ref P r D y)
    let H := fun q y=>G (L q) y-lift (b q) (Z (k (p q)) (b q) E y)
    let W := fun q=>correction (k (p q)) (b q) (t q) E
    let u := fun q y=>β q • ((lift (b q)).adjoint (W q y)+(lift (t q)).adjoint (H q y))
    let δ := fun q y=>(toDual ℝ X).symm ((fderiv ℝ (L q) y).comp (inl ℝ X A))-
      VisitTerminalRoughSelectedFisher.score (k (p q)) J
      (rawRead (b q) (E.symm y))
    Measurable f.uncurry ∧ Measurable z.uncurry ∧ Measurable δ.uncurry ∧
      Measurable (fun q : T×S=>ENNReal.ofReal (‖u q.1 q.2‖^2+‖Ri (H q.1 q.2)‖^2)) := by
  intro f z L H W u δ
  let : MeasurableSpace (S→L[ℝ]ℝ) := borel _
  let : BorelSpace (S→L[ℝ]ℝ) := ⟨rfl⟩
  let : MeasurableSpace (X→L[ℝ]A) := borel _
  let : BorelSpace (X→L[ℝ]A) := ⟨rfl⟩
  let k₀ (q : T) : Joint X→ℝ := k (p q)
  have mk : Measurable k₀.uncurry :=
    hk.comp ((mp.comp measurable_fst).prodMk measurable_snd)
  have hk₀ (q : T) : ContDiff ℝ 2 (k₀ q) ∧ ∀x,0<k₀ q x := hK _ (hp q)
  have mRead := inverse_read_meas E hI.continuous b mb
  let : MeasurableSpace (Y→L[ℝ]ℝ) := borel _
  let : BorelSpace (Y→L[ℝ]ℝ) := ⟨rfl⟩
  obtain ⟨mMidD,hMidD⟩ := mid_derivative (T:=T) (d:=d) k₀ mk hk₀
  have mMom := old_momentum_score (T:=T) (d:=d) k₀ mMidD
  have mZZ := old_momentum_transport (T:=T) (d:=d) (n:=n) E b mRead k₀ mMom hMidD
  have mOld := read_pullback_meas (T:=T) (F:=X) E b mRead
    (fun q y=>VisitTerminalRoughSelectedFisher.score (k₀ q) J y)
    (old_position_score (T:=T) (d:=d) J hJ k₀ mMidD)
  have mF : Measurable f.uncurry :=
    V0808MixedT4NativeDensityBorelCore.obs_raw_meas E hI k hk (b ∘ Prod.fst)
      (fun i=>(mb i).comp measurable_fst) (p ∘ Prod.fst) (mp.comp measurable_fst) Prod.snd measurable_snd
  have mD : Measurable (fun q : T×S=>fderiv ℝ (L q.1) q.2) :=
    log_derivative P hr D E hE hI k₀ b hk₀ mF
  let pos : (S→L[ℝ]ℝ)→L[ℝ]X :=
    ((toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
      ((compL ℝ X S ℝ).flip (inl ℝ X A))
  let arr : (S→L[ℝ]ℝ)→L[ℝ]A :=
    ((toDual ℝ A).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
      ((compL ℝ A S ℝ).flip (inr ℝ X A))
  have mPos : Measurable (fun q : T×S=>pos (fderiv ℝ (L q.1) q.2)) :=
    pos.continuous.measurable.comp mD
  have mArr : Measurable (fun q : T×S=>G (L q.1) q.2) :=
    arr.continuous.measurable.comp mD
  have mCb : Measurable (fun q : T×S=>lift (d:=d) (b q.1)) :=
    (column_meas (d:=d) b mb).comp measurable_fst
  have mLb : Measurable (fun q : T×S=>lift (b q.1) (Z (k₀ q.1) (b q.1) E q.2)) :=
    applied _ _ mCb mZZ
  have mH : Measurable H.uncurry := mArr.sub mLb
  have mz : Measurable z.uncurry := ((mβ.comp measurable_fst).inv).smul mZZ
  have md : Measurable δ.uncurry := mPos.sub mOld
  have mPay : Measurable (fun q : T×S=>ENNReal.ofReal (‖u q.1 q.2‖^2+‖Ri (H q.1 q.2)‖^2)) :=
    paired_square E (hE.of_le (by norm_num)) hI.continuous Ri β mβ b t mb mt k₀ H mH mZZ
  exact ⟨mF,mz,md,mPay⟩

set_option maxHeartbeats 600000 in
private theorem frozen_borel {T : Type*} [MeasurableSpace T]
    (E : S≃S) (hE : ContDiff ℝ 2 E) (hI : Continuous E.symm) (R : A→L[ℝ]A)
    (v : T→Fin n→ℝ) (mv : ∀i,Measurable (fun q=>v q i)) :
    Measurable (fun q : T×(X×(A×X))=>V0808GainB2IntegratedGeometry.frozen E R (v q.1) q.2) := by
  let K := X×(A×X)
  let : MeasurableSpace (X→L[ℝ]A) := borel _
  let : BorelSpace (X→L[ℝ]A) := ⟨rfl⟩
  let : MeasurableSpace (A→L[ℝ]A) := borel _
  let : BorelSpace (A→L[ℝ]A) := ⟨rfl⟩
  let M (w : K) : A→L[ℝ]A := arrayCut (fderiv ℝ E (E.symm (w.1,w.2.1)))
  have cIn : Continuous (fun w : K=>(w.1,w.2.1)) :=
    continuous_fst.prodMk continuous_snd.fst
  have cM : Continuous M :=
    arrayCut.continuous.comp ((hE.continuous_fderiv (by norm_num)).comp (hI.comp cIn))
  let vclm (q : T×K) : X→L[ℝ]A := lift (v q.1)
  let vec (q : T×K) : A := vclm q q.2.2.2
  have mLift : Measurable vclm := (column_meas (d:=d) v mv).comp measurable_fst
  have mV : Measurable vec :=
    applied (T:=T×K) (E:=X) (F:=A) vclm (fun q : T×K=>q.2.2.2) mLift measurable_snd.snd.snd
  have mM : Measurable (fun q : T×K=>M q.2) := cM.measurable.comp measurable_snd
  have mUp : Measurable (fun q : T×K=>M q.2 (vec q)) :=
    applied_finite (T:=T×K) (U:=A) (F:=A) (fun q=>M q.2) vec mM mV
  have hf : (fun q : T×K=>V0808GainB2IntegratedGeometry.frozen E R (v q.1) q.2) =
      (fun q : T×K=>R (M q.2 (vec q)-vec q)) := by
    funext q
    rfl
  rw [hf]
  exact R.continuous.measurable.comp (mUp.sub mV)

set_option maxHeartbeats 650000 in
/-- The B2 tangent is a hold-fixed derivative in the physical sample,
with both its trial column and its momentum mark as Borel parameters. -/
theorem tangent {T : Type*} [MeasurableSpace T]
    (E : S≃S) (hE : ContDiff ℝ 2 E) (hI : ContDiff ℝ 1 E.symm) (R : A→L[ℝ]A)
    (v : T→Fin n→ℝ) (mv : ∀i,Measurable (fun q=>v q i))
    (z : T×S→X) (mz : Measurable z) :
    Measurable (fun q : T×S=>V0808GainB2IntegratedGeometry.tangent E R (v q.1) q.2 (z q)) := by
  let K := X×(A×X)
  let : MeasurableSpace (K→L[ℝ]A) := borel _
  let : BorelSpace (K→L[ℝ]A) := ⟨rfl⟩
  let : MeasurableSpace (X→L[ℝ]A) := borel _
  let : BorelSpace (X→L[ℝ]A) := ⟨rfl⟩
  let F (q : T) : K→A := V0808GainB2IntegratedGeometry.frozen E R (v q)
  have mF : Measurable F.uncurry := frozen_borel E hE hI.continuous R v mv
  have hD (q : T) : Differentiable ℝ (F q) :=
    (V0808GainB2IntegratedGeometry.frozen_reg E hE hI R (v q)).differentiable one_ne_zero
  have mfD : Measurable (fun q : T×K=>fderiv ℝ (F q.1) q.2) :=
    V0808BorelSpatialJets.fderiv_joint F mF hD
  let read (q : T×S) : T×K := (q.1,(q.2.1,(q.2.2,z q)))
  have mRead : Measurable read :=
    measurable_fst.prodMk (measurable_snd.fst.prodMk (measurable_snd.snd.prodMk mz))
  let cut : (K→L[ℝ]A)→L[ℝ](X→L[ℝ]A) :=
    (compL ℝ X K A).flip (inl ℝ X (A×X))
  change Measurable (fun q : T×S=>cut (fderiv ℝ (F (read q).1) (read q).2))
  exact cut.continuous.measurable.comp (mfD.comp mRead)

/-- Transport a paid Borel square through the literal Haar density, with
no joint choice of an observed regular conditional law. -/
theorem integrated {T : Type*} [MeasurableSpace T] (m : Measure S) [SFinite m]
    (f : T→S→ℝ) (cost : T→S→ℝ≥0∞)
    (mf : Measurable f.uncurry) (mC : Measurable cost.uncurry) :
    Measurable (fun q=>∫⁻y,cost q y ∂RelativeDeBruijn.densityLaw m (f q)) := by
  have h : ∀q,(∫⁻ y,cost q y ∂RelativeDeBruijn.densityLaw m (f q))=
      ∫⁻y,ENNReal.ofReal (f q y)*cost q y ∂m := by
    intro q
    have hm : Measurable (fun y=>ENNReal.ofReal (f q y)) :=
      (mf.comp (measurable_const.prodMk measurable_id : Measurable (fun y : S=>(q,y)))).ennreal_ofReal
    have hc : Measurable (cost q) := mC.comp (measurable_const.prodMk measurable_id)
    exact lintegral_withDensity_eq_lintegral_mul m hm hc
  simp_rw [h]
  exact (mf.ennreal_ofReal.mul mC).lintegral_prod_right'

end
end ColdStartV13.V0808GainStarBillBorel
#assert_standard_axioms ColdStartV13.V0808GainStarBillBorel.ambient
#assert_standard_axioms ColdStartV13.V0808GainStarBillBorel.tangent
#assert_standard_axioms ColdStartV13.V0808GainStarBillBorel.integrated
