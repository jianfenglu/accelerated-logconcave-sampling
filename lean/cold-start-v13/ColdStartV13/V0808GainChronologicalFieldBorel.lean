import ColdStartV13.V0808BorelSpatialJets
import ColdStartV13.V0808MixedT4NativeDensityBorelCore
import ColdStartV13.VisitActualAngularMixed
import ColdStartV13.VisitLiteralColumnVelocity
import ColdStartV13.VisitPositionMixedScore

namespace ColdStartV13.V0808GainChronologicalFieldBorel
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
open scoped ContDiff Gradient RealInnerProductSpace BigOperators
noncomputable section
variable {d n : ℕ} {T : Type*} [MeasurableSpace T]
local notation "X" => Space d
local notation "Y" => X×X
local notation "S" => State d n
local notation "A" => ArraySpace n d

/-- Evaluate through a finite basis, so elaboration never has to find a
second-countable topology on a space of ambient array operators. -/
theorem applied {Q U F : Type*} [MeasurableSpace Q]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U] [BorelSpace U]
    [FiniteDimensional ℝ U]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F]
    [MeasurableSpace (U→L[ℝ]F)] [BorelSpace (U→L[ℝ]F)]
    (f : Q→U→L[ℝ]F) (g : Q→U) (hf : Measurable f) (hg : Measurable g) :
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


/-! The next opaque gates each have only one native formula to normalize.
The final sum consumes explicitly typed fields, not reducible chart expressions. -/
private theorem inverse_read (E : S≃S) (hI : Continuous E.symm)
    (b : T→Fin n→ℝ) (mb : ∀i,Measurable (fun q=>b q i)) :
    Measurable (fun q : T×S=>((E.symm q.2).1,(lift (b q.1)).adjoint (E.symm q.2).2)) := by
  let : MeasurableSpace (X→L[ℝ]A) := borel _
  let : BorelSpace (X→L[ℝ]A) := ⟨rfl⟩
  let : MeasurableSpace (A→L[ℝ]X) := borel _
  let : BorelSpace (A→L[ℝ]X) := ⟨rfl⟩
  let adj : (X→L[ℝ]A) ≃ₗᵢ[ℝ] (A→L[ℝ]X) := ContinuousLinearMap.adjoint
  let Cb (q : T×S) : X→L[ℝ]A := lift (b q.1)
  have mCb : Measurable Cb := (liftColumnCLM n d).continuous.measurable.comp
    ((Measurable.of_eval mb).comp measurable_fst)
  let I (q : T×S) : S := E.symm q.2
  have mI : Measurable I := hI.measurable.comp measurable_snd
  have m2 : Measurable (fun q=>adj (Cb q) (I q).2) :=
    applied (U:=A) (F:=X) (fun q=>adj (Cb q)) (fun q=>(I q).2)
      (adj.continuous.measurable.comp mCb) mI.snd
  exact mI.fst.prodMk m2

/-- Transport through a *typed* product map, before substituting charts.
The outer field and the two coordinate maps stay opaque to elaboration. -/
private theorem pullback_fields (F : T→Y→X) (mF : Measurable F.uncurry)
    (cF : ∀q,ContDiff ℝ 1 (F q)) (Q : T→S→Y) (mQ : Measurable Q.uncurry)
    (cQ : ∀q,ContDiff ℝ 1 (Q q)) (ZZ : T→S→X)
    (he : ∀(q : T) (y : S),ZZ q y=F q (Q q y)) :
    Measurable ZZ.uncurry ∧ (∀q,ContDiff ℝ 1 (ZZ q)) := by
  let re (z : T×S) : T×Y := (z.1,Q z.1 z.2)
  have mre : Measurable re :=
    (measurable_fst : Measurable (Prod.fst : T×S→T)).prodMk mQ
  have hMeas : Measurable (F.uncurry ∘ re) := mF.comp mre
  have hEq : ZZ.uncurry = F.uncurry ∘ re := by
    funext z
    exact he z.1 z.2
  constructor
  · rw [hEq]
    exact hMeas
  · intro q
    have heq : ZZ q=F q ∘ Q q := funext (he q)
    rw [heq]
    exact (cF q).comp (cQ q)

set_option maxHeartbeats 550000 in
private theorem mid_fields (k₀ : T→Joint X→ℝ) (mk : Measurable k₀.uncurry)
    (hk : ∀q,ContDiff ℝ 2 (k₀ q) ∧ ∀x,0<k₀ q x) :
    let M₀ (q : T) : Y→ℝ := mid (k₀ q)
    Measurable M₀.uncurry ∧ (∀q,ContDiff ℝ 2 (M₀ q)) := by
  intro M₀
  let toJ : Y≃L[ℝ]Joint X := (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm
  let re (z : T×Y) : T×Joint X := (z.1,toJ z.2)
  have mre : Measurable re :=
    (measurable_fst : Measurable (Prod.fst : T×Y→T)).prodMk
      (toJ.continuous.measurable.comp (measurable_snd : Measurable (Prod.snd : T×Y→Y)))
  have mK : Measurable (k₀.uncurry ∘ re) := mk.comp mre
  refine ⟨mK.log,?_⟩
  intro q
  exact (((hk q).1.log (fun y=>((hk q).2 y).ne')).comp toJ.contDiff)

set_option maxHeartbeats 550000 in
private theorem score_fields (L : T→Y→ℝ) (mL : Measurable L.uncurry)
    (cL : ∀q,ContDiff ℝ 2 (L q)) :
    let F (q : T) : Y→X := momScore (L q)
    Measurable F.uncurry ∧ (∀q,ContDiff ℝ 1 (F q)) := by
  intro F
  let : MeasurableSpace (Y→L[ℝ]ℝ) := borel _
  let : BorelSpace (Y→L[ℝ]ℝ) := ⟨rfl⟩
  let D (q : T×Y) : Y→L[ℝ]ℝ := fderiv ℝ (L q.1) q.2
  have mD : Measurable D :=
    V0808BorelSpatialJets.fderiv_joint L mL (fun q=>(cL q).differentiable (by norm_num))
  let G : (Y→L[ℝ]ℝ)→L[ℝ]X := siteGradient right
  have mF : Measurable (fun q : T×Y=>G (D q)) := G.continuous.measurable.comp mD
  exact ⟨mF,fun q=>momScore_smooth _ (cL q)⟩

private theorem inverse_read_smooth (E : S≃S) (hI : ContDiff ℝ 1 E.symm) (c : Fin n→ℝ) :
    ContDiff ℝ 1 (fun y : S=>((E.symm y).1,(lift (d:=d) c).adjoint (E.symm y).2)) := by
  have h₁ : ContDiff ℝ 1 (fun y : S=>(E.symm y).1) := contDiff_fst.comp hI
  have h₂ : ContDiff ℝ 1 (fun y : S=>(lift (d:=d) c).adjoint (E.symm y).2) :=
    ((lift (d:=d) c).adjoint.contDiff.comp contDiff_snd).comp hI
  exact h₁.prodMk h₂

set_option maxHeartbeats 1000000 in
private theorem momentum_fields (E : S≃S) (hI : ContDiff ℝ 3 E.symm)
    (b : T→Fin n→ℝ) (mb : ∀i,Measurable (fun q=>b q i))
    (k₀ : T→Joint X→ℝ) (mk : Measurable k₀.uncurry)
    (hk : ∀q,ContDiff ℝ 2 (k₀ q) ∧ ∀x,0<k₀ q x) :
    let ZZ := fun q=>Z (k₀ q) (b q) E
    Measurable ZZ.uncurry ∧ (∀q,ContDiff ℝ 1 (ZZ q)) := by
  intro ZZ
  let Q (q : T) (y : S) : Y := ((E.symm y).1,(lift (b q)).adjoint (E.symm y).2)
  let M₀ (q : T) : Y→ℝ := mid (k₀ q)
  let F (q : T) : Y→X := momScore (M₀ q)
  have hMid : Measurable M₀.uncurry ∧ (∀q,ContDiff ℝ 2 (M₀ q)) := mid_fields k₀ mk hk
  have hMom : Measurable F.uncurry ∧ (∀q,ContDiff ℝ 1 (F q)) :=
    score_fields M₀ hMid.1 hMid.2
  have mQ : Measurable Q.uncurry := inverse_read E hI.continuous b mb
  have hI₁ : ContDiff ℝ 1 E.symm := hI.of_le (by norm_num)
  have cQ (q : T) : ContDiff ℝ 1 (Q q) := inverse_read_smooth E hI₁ (b q)
  have zzEq (q : T) (y : S) : ZZ q y=F q (Q q y) := by
    symm
    exact momScore_eq_gradient (M₀ q) (Q q y) ((hMid.2 q).differentiable (by norm_num) (Q q y))
  exact pullback_fields F hMom.1 hMom.2 Q mQ cQ ZZ zzEq

set_option maxHeartbeats 1000000 in
private theorem log_fields (P : Measure X) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r)
    (D : A→L[ℝ]X) (E : S≃S) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (k : ℝ→Joint X→ℝ) (hk : Measurable k.uncurry)
    (hK : ∀p,10≤p→ContDiff ℝ 2 (k p) ∧ ∀x,0<k p x)
    (p : T→ℝ) (mp : Measurable p) (hp : ∀q,10≤p q)
    (b : T→Fin n→ℝ) (mb : ∀i,Measurable (fun q=>b q i)) :
    let L (q : T) (y : S) := Real.log (obs E (raw (k (p q)) (b q)) y/ref P r D y)
    Measurable L.uncurry ∧ (∀q,ContDiff ℝ 2 (L q)) := by
  intro L
  have hRef := (reference_density P hr D).2
  have mF : Measurable (fun q : T×S=>obs E (raw (k (p q.1)) (b q.1)) q.2) :=
    V0808MixedT4NativeDensityBorelCore.obs_raw_meas E hI k hk (b ∘ Prod.fst)
      (fun i=>(mb i).comp measurable_fst) (p ∘ Prod.fst) (mp.comp measurable_fst) Prod.snd measurable_snd
  refine ⟨(mF.div (hRef.1.continuous.measurable.comp measurable_snd)).log,?_⟩
  intro q
  let vol₀ := vol d n
  let : vol₀.IsAddHaarMeasure := by unfold vol₀ vol; infer_instance
  obtain ⟨hc,hP⟩ := hK _ (hp q)
  obtain ⟨hR,hRp⟩ := raw_jets _ hc hP (b q)
  have hF := (VisitFullArrayChart.positive_C2_density_of_chart vol₀ E hE hI _ hR hRp).2
  exact (hF.1.div hRef.1 (fun y=>(hRef.2 y).ne')).log
    (fun y=>(div_pos (hF.2 y) (hRef.2 y)).ne')

private def arrayCovector : (S→L[ℝ]ℝ)→L[ℝ]A :=
  ((toDual ℝ A).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((compL ℝ A S ℝ).flip (inr ℝ X A))

private theorem held_fields (L : T→S→ℝ) (mL : Measurable L.uncurry)
    (cL : ∀q,ContDiff ℝ 2 (L q)) (ZZ : T→S→X) (mZZ : Measurable ZZ.uncurry)
    (cZZ : ∀q,ContDiff ℝ 1 (ZZ q)) (b : T→Fin n→ℝ) (mb : ∀i,Measurable (fun q=>b q i)) :
    let H (q : T) (y : S) := G (L q) y-lift (b q) (ZZ q y)
    Measurable H.uncurry ∧ (∀q,ContDiff ℝ 1 (H q)) ∧
      Measurable (fun q : T×S=>fderiv ℝ (L q.1) q.2) := by
  intro H
  let : MeasurableSpace (X→L[ℝ]A) := borel _
  let : BorelSpace (X→L[ℝ]A) := ⟨rfl⟩
  let : MeasurableSpace (S→L[ℝ]ℝ) := borel _
  let : BorelSpace (S→L[ℝ]ℝ) := ⟨rfl⟩
  let Cb (q : T×S) : X→L[ℝ]A := lift (b q.1)
  have mCb : Measurable Cb := (liftColumnCLM n d).continuous.measurable.comp
    ((Measurable.of_eval mb).comp measurable_fst)
  have mDL : Measurable (fun q : T×S=>fderiv ℝ (L q.1) q.2) :=
    V0808BorelSpatialJets.fderiv_joint L mL (fun q=>(cL q).differentiable (by norm_num))
  let extract : (S→L[ℝ]ℝ)→L[ℝ]A := arrayCovector
  have mGL : Measurable (fun q : T×S=>G (L q.1) q.2) := extract.continuous.measurable.comp mDL
  have mZb : Measurable (fun q : T×S=>Cb q (ZZ q.1 q.2)) :=
    applied (U:=X) (F:=A) Cb ZZ.uncurry mCb mZZ
  refine ⟨mGL.sub mZb,?_,mDL⟩
  intro q
  exact (extract.contDiff.comp ((cL q).fderiv_right (by norm_num))).sub
    ((lift (b q)).contDiff.comp (cZZ q))

private def arrayCut : (S→L[ℝ]S)→L[ℝ](A→L[ℝ]A) :=
  ((compL ℝ A S A) (snd ℝ X A)).comp ((compL ℝ A S S).flip (inr ℝ X A))

private theorem correction_fields (E : S≃S) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (b t : T→Fin n→ℝ) (mt : ∀i,Measurable (fun q=>t q i)) (k₀ : T→Joint X→ℝ)
    (ZZ : T→S→X) (mZZ : Measurable ZZ.uncurry) (cZZ : ∀q,ContDiff ℝ 1 (ZZ q))
    (hZZ : ∀q,ZZ q=Z (k₀ q) (b q) E) :
    let W := fun q=>correction (k₀ q) (b q) (t q) E
    Measurable W.uncurry ∧ (∀q,ContDiff ℝ 1 (W q)) := by
  intro W
  let : MeasurableSpace (X→L[ℝ]A) := borel _
  let : BorelSpace (X→L[ℝ]A) := ⟨rfl⟩
  let : MeasurableSpace (A→L[ℝ]A) := borel _
  let : BorelSpace (A→L[ℝ]A) := ⟨rfl⟩
  let Ct (q : T×S) : X→L[ℝ]A := lift (t q.1)
  have mCt : Measurable Ct := (liftColumnCLM n d).continuous.measurable.comp
    ((Measurable.of_eval mt).comp measurable_fst)
  let corrOp (y : S) : A→L[ℝ]A := arrayJac E (E.symm y)-ContinuousLinearMap.id ℝ A
  let ext : (S→L[ℝ]S)→L[ℝ](A→L[ℝ]A) := arrayCut
  have cCorr : ContDiff ℝ 1 corrOp :=
    (ext.contDiff.comp ((hE.fderiv_right (m:=1) (by norm_num)).comp
      (hI.of_le (by norm_num)))).sub contDiff_const
  have wEq (q : T) (y : S) : W q y=corrOp y (lift (t q) (ZZ q y)) := by
    rw [hZZ q]
    exact correction_literal _ _ _ _ _
  constructor
  · have mV : Measurable (fun q : T×S=>Ct q (ZZ q.1 q.2)) :=
      applied (U:=X) (F:=A) Ct ZZ.uncurry mCt mZZ
    have mG : Measurable (fun q : T×S=>corrOp q.2) :=
      cCorr.continuous.measurable.comp measurable_snd
    change Measurable (fun q : T×S=>W q.1 q.2)
    simp_rw [wEq]
    exact applied (U:=A) (F:=A) _ _ mG mV
  · intro q
    rw [show W q=(fun y=>corrOp y (lift (t q) (ZZ q y))) from funext (wEq q)]
    exact cCorr.clm_apply ((lift (t q)).contDiff.comp (cZZ q))

private theorem scaled_fields (β : T→ℝ) (mβ : Measurable β)
    (b t : T→Fin n→ℝ) (mb : ∀i,Measurable (fun q=>b q i)) (mt : ∀i,Measurable (fun q=>t q i))
    (ZZ : T→S→X) (mZZ : Measurable ZZ.uncurry) (cZZ : ∀q,ContDiff ℝ 1 (ZZ q))
    (H W : T→S→A) (mH : Measurable H.uncurry) (mW : Measurable W.uncurry)
    (cH : ∀q,ContDiff ℝ 1 (H q)) (cW : ∀q,ContDiff ℝ 1 (W q)) :
    let z (q : T) (y : S) := (β q)⁻¹ • ZZ q y
    let u (q : T) (y : S) := β q • ((lift (b q)).adjoint (W q y)+(lift (t q)).adjoint (H q y))
    Measurable z.uncurry ∧ (∀q,ContDiff ℝ 1 (z q)) ∧
      Measurable u.uncurry ∧ (∀q,ContDiff ℝ 1 (u q)) := by
  intro z u
  let : MeasurableSpace (X→L[ℝ]A) := borel _
  let : BorelSpace (X→L[ℝ]A) := ⟨rfl⟩
  let : MeasurableSpace (A→L[ℝ]X) := borel _
  let : BorelSpace (A→L[ℝ]X) := ⟨rfl⟩
  let adj : (X→L[ℝ]A) ≃ₗᵢ[ℝ] (A→L[ℝ]X) := ContinuousLinearMap.adjoint
  let Cb (q : T×S) : X→L[ℝ]A := lift (b q.1)
  let Ct (q : T×S) : X→L[ℝ]A := lift (t q.1)
  have mCb : Measurable Cb := (liftColumnCLM n d).continuous.measurable.comp
    ((Measurable.of_eval mb).comp measurable_fst)
  have mCt : Measurable Ct := (liftColumnCLM n d).continuous.measurable.comp
    ((Measurable.of_eval mt).comp measurable_fst)
  have mbW : Measurable (fun q : T×S=>adj (Cb q) (W q.1 q.2)) :=
    applied (U:=A) (F:=X) (fun q=>adj (Cb q)) W.uncurry (adj.continuous.measurable.comp mCb) mW
  have mtH : Measurable (fun q : T×S=>adj (Ct q) (H q.1 q.2)) :=
    applied (U:=A) (F:=X) (fun q=>adj (Ct q)) H.uncurry (adj.continuous.measurable.comp mCt) mH
  have mz : Measurable z.uncurry := ((mβ.comp measurable_fst).inv).smul mZZ
  have mu : Measurable u.uncurry := (mβ.comp measurable_fst).smul (mbW.add mtH)
  refine ⟨mz,fun q=>(cZZ q).const_smul _,mu,?_⟩
  intro q
  exact (((lift (b q)).adjoint.contDiff.comp (cW q)).add
    ((lift (t q)).adjoint.contDiff.comp (cH q))).const_smul _

set_option maxHeartbeats 1100000 in
theorem fields (P : Measure X) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r)
    (D : A→L[ℝ]X) (E : S≃S) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (k : ℝ→Joint X→ℝ) (hk : Measurable k.uncurry)
    (hK : ∀p,10≤p→ContDiff ℝ 2 (k p) ∧ ∀x,0<k p x)
    (p : T→ℝ) (mp : Measurable p) (hp : ∀q,10≤p q)
    (β : T→ℝ) (mβ : Measurable β)
    (b t : T→Fin n→ℝ) (mb : ∀i,Measurable (fun q=>b q i)) (mt : ∀i,Measurable (fun q=>t q i)) :
    let z := fun q y=>(β q)⁻¹ • Z (k (p q)) (b q) E y
    let L := fun q (y : S)=>Real.log (obs E (raw (k (p q)) (b q)) y/ref P r D y)
    let H := fun q y=>G (L q) y-lift (b q) (Z (k (p q)) (b q) E y)
    let W := fun q=>correction (k (p q)) (b q) (t q) E
    let u := fun q y=>β q • ((lift (b q)).adjoint (W q y)+(lift (t q)).adjoint (H q y))
    Measurable u.uncurry ∧ Measurable H.uncurry ∧ Measurable W.uncurry ∧
    Measurable z.uncurry ∧ Measurable (fun q : T×S=>fderiv ℝ (L q.1) q.2) ∧
      (∀q,ContDiff ℝ 1 (z q)) ∧ (∀q,ContDiff ℝ 1 (u q)) ∧
      (∀q,ContDiff ℝ 1 (W q)) ∧ (∀q,ContDiff ℝ 1 (H q)) := by
  intro z L H W u
  let k₀ (q : T) : Joint X→ℝ := k (p q)
  let ZZ (q : T) : S→X := Z (k₀ q) (b q) E
  have mk₀ : Measurable k₀.uncurry := hk.comp ((mp.comp measurable_fst).prodMk measurable_snd)
  have hk₀ (q : T) : ContDiff ℝ 2 (k₀ q) ∧ ∀x,0<k₀ q x := hK (p q) (hp q)
  have hMom : Measurable ZZ.uncurry ∧ (∀q,ContDiff ℝ 1 (ZZ q)) :=
    momentum_fields E hI b mb k₀ mk₀ hk₀
  have hLog : Measurable L.uncurry ∧ (∀q,ContDiff ℝ 2 (L q)) :=
    log_fields P hr D E hE hI k hk hK p mp hp b mb
  have hHeld : Measurable H.uncurry ∧ (∀q,ContDiff ℝ 1 (H q)) ∧
      Measurable (fun q : T×S=>fderiv ℝ (L q.1) q.2) :=
    held_fields L hLog.1 hLog.2 ZZ hMom.1 hMom.2 b mb
  have hCorr : Measurable W.uncurry ∧ (∀q,ContDiff ℝ 1 (W q)) :=
    correction_fields E hE hI b t mt k₀ ZZ hMom.1 hMom.2 (fun _=>rfl)
  have hScaled : Measurable z.uncurry ∧ (∀q,ContDiff ℝ 1 (z q)) ∧
      Measurable u.uncurry ∧ (∀q,ContDiff ℝ 1 (u q)) :=
    scaled_fields β mβ b t mb mt ZZ hMom.1 hMom.2 H W hHeld.1 hCorr.1 hHeld.2.1 hCorr.2
  obtain ⟨mz,cz,mu,cu⟩ := hScaled
  exact ⟨mu,hHeld.1,hCorr.1,mz,hHeld.2.2,cz,cu,hCorr.2,hHeld.2.1⟩

theorem measured (P : Measure X) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r)
    (D : A→L[ℝ]X) (E : S≃S) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (_R Ri : A→L[ℝ]A) (_j : Fin n)
    (k : ℝ→Joint X→ℝ) (hk : Measurable k.uncurry)
    (hK : ∀p,10≤p→ContDiff ℝ 2 (k p) ∧ ∀x,0<k p x)
    (p : T→ℝ) (mp : Measurable p) (hp : ∀q,10≤p q)
    (β : T→ℝ) (mβ : Measurable β)
    (b t : T→Fin n→ℝ) (mb : ∀i,Measurable (fun q=>b q i)) (mt : ∀i,Measurable (fun q=>t q i)) :
    let z := fun q y=>(β q)⁻¹ • Z (k (p q)) (b q) E y
    let L := fun q (y : S)=>Real.log (obs E (raw (k (p q)) (b q)) y/ref P r D y)
    let H := fun q y=>G (L q) y-lift (b q) (Z (k (p q)) (b q) E y)
    let W := fun q=>correction (k (p q)) (b q) (t q) E
    let u := fun q y=>β q • ((lift (b q)).adjoint (W q y)+(lift (t q)).adjoint (H q y))
    Measurable u.uncurry ∧ Measurable (fun q : T×S=>Ri (H q.1 q.2)) ∧ Measurable W.uncurry ∧
    Measurable z.uncurry ∧ Measurable (fun q : T×S=>fderiv ℝ (L q.1) q.2) := by
  intro z L H W u
  obtain ⟨mu,mH,mW,mz,mL,_,_,_,_⟩ := fields P hr D E hE hI k hk hK p mp hp β mβ b t mb mt
  exact ⟨mu,Ri.continuous.measurable.comp mH,mW,mz,mL⟩

theorem momentum_meas (E : S≃S) (hI : ContDiff ℝ 3 E.symm)
    (k : ℝ→Joint X→ℝ) (hk : Measurable k.uncurry)
    (hK : ∀p,10≤p→ContDiff ℝ 2 (k p) ∧ ∀x,0<k p x)
    (p : T→ℝ) (mp : Measurable p) (hp : ∀q,10≤p q)
    (β : T→ℝ) (mβ : Measurable β) (b : T→Fin n→ℝ)
    (mb : ∀i,Measurable (fun q=>b q i)) :
    Measurable (fun q : T×S=>(β q.1)⁻¹ • Z (k (p q.1)) (b q.1) E q.2) := by
  let k₀ (q : T) : Joint X→ℝ := k (p q)
  have mk₀ : Measurable k₀.uncurry := hk.comp ((mp.comp measurable_fst).prodMk measurable_snd)
  have hk₀ (q : T) : ContDiff ℝ 2 (k₀ q) ∧ ∀x,0<k₀ q x := hK (p q) (hp q)
  exact ((mβ.comp measurable_fst).inv).smul (momentum_fields E hI b mb k₀ mk₀ hk₀).1


end
end ColdStartV13.V0808GainChronologicalFieldBorel
#assert_standard_axioms ColdStartV13.V0808GainChronologicalFieldBorel.fields
#assert_standard_axioms ColdStartV13.V0808GainChronologicalFieldBorel.measured
#assert_standard_axioms ColdStartV13.V0808GainChronologicalFieldBorel.momentum_meas
