import ColdStartV13.VisitLiveGaussianStep

/-! Conditional law certificates close under a real source visit node.
Each child is certified for *every* possible entry state. Its tape
can be a different finite product, and its entry state may depend on
the raw parent clock inputs. -/
namespace ColdStartV13.VisitNormalizedProgram

open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitController ColdStartV13.VisitStorageBridge ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitGaussianBlocks ColdStartV13.VisitShiftVariance ColdStartV13.VisitLiveGaussianStep

noncomputable section

structure CertifiedReturn (H : Type*) [MeasurableSpace H] (d : ℕ) where
  Tape : Type
  [tapeMeasurable : MeasurableSpace Tape]
  law : Measure Tape
  [lawProb : IsProbabilityMeasure law]
  run : H × Tape → Space d
  runMeasurable : Measurable run
  normalized : ∀ h, law.map (run ∘ Prod.mk h) = stdGaussian (Space d)

attribute [instance] CertifiedReturn.tapeMeasurable CertifiedReturn.lawProb

variable {H : Type*} [MeasurableSpace H] {d : ℕ}

/-- A formal standardized latent at a zero-variance leaf. Its eventual
physical coefficient is zero, so this can be kept strictly proof-only. -/
def terminal (H : Type*) [MeasurableSpace H] (d : ℕ) : CertifiedReturn H d where
  Tape := Space d
  law := stdGaussian (Space d)
  run := Prod.snd
  runMeasurable := measurable_snd
  normalized := fun _ => Measure.map_id

section Assoc
variable {T1 T2 T3 T4 : Type*}
  [MeasurableSpace T1] [MeasurableSpace T2] [MeasurableSpace T3] [MeasurableSpace T4]

def centerAssoc : ((((H × T1) × T2) × T3) × T4) ≃ᵐ H × (((T1 × T2) × T3) × T4) :=
  (((MeasurableEquiv.prodAssoc.prodCongr (MeasurableEquiv.refl T3)).trans
    MeasurableEquiv.prodAssoc).prodCongr (MeasurableEquiv.refl T4)).trans MeasurableEquiv.prodAssoc

theorem centerAssoc_preserves (μ : Measure H) (m1 : Measure T1) (m2 : Measure T2)
    (m3 : Measure T3) (m4 : Measure T4) [SFinite μ] [SFinite m1] [SFinite m2] [SFinite m3] [SFinite m4] :
    MeasurePreserving (centerAssoc (H:=H)) ((((μ.prod m1).prod m2).prod m3).prod m4)
      (μ.prod (((m1.prod m2).prod m3).prod m4)) := by
  have h12 := measurePreserving_prodAssoc μ m1 m2
  have h123 := (measurePreserving_prodAssoc μ (m1.prod m2) m3).comp
    (h12.prod (MeasurePreserving.id m3))
  exact (measurePreserving_prodAssoc μ ((m1.prod m2).prod m3) m4).comp
    (h123.prod (MeasurePreserving.id m4))
end Assoc

/-- Every measurable normalized child with an arbitrary entry-state
routine is acceptable. The joint measurable skew may be the actual
frozen-center posterior clock. The parent program is a single
measurable map and is certified for all entry states. -/
def sourceNode {A K s n : ℕ} {cfg : Config (s*A) d}
    (live : Live A K s d n cfg) (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hcut : A^2≤K)
    (hd : n+1<K/2)
    (Ψ : H→(Space d × Space d)→(Space d × Space d))
    (hΨ : Measurable (Function.uncurry Ψ))
    (hSkew : ∀ h, Measure.map (Ψ h) ((stdGaussian (Space d)).prod (stdGaussian (Space d))) =
      (stdGaussian (Space d)).prod (stdGaussian (Space d)))
    (refs : Fin cfg.row.refs.length → CertifiedReturn H d)
    (outs : VisitGrid.Clock (s*A) → CertifiedReturn H d)
    (refState : Fin cfg.row.refs.length → H→H) (hr : ∀ i, Measurable (refState i))
    (outState : VisitGrid.Clock (s*A) → (H×(Space d×Space d))→H)
    (ho : ∀ i, Measurable (outState i)) : CertifiedReturn H d := by
  let g := stdGaussian (Space d)
  let S := fun i => (refs i).Tape
  let O := fun i => (outs i).Tape
  let ν : ∀ i, Measure (S i) := fun i => (refs i).law
  let νout : ∀ i, Measure (O i) := fun i => (outs i).law
  let T := (((Space d × (∀ i, S i)) × Space d) × (∀ i, O i))
  let mTape : Measure T := ((g.prod (Measure.pi ν)).prod g).prod (Measure.pi νout)
  let N := K/2-(n+2)
  let W := referenceProjection (Precision.q A K) N cfg ∘ packingWithFirst
  let X := fun (h : H) (z : Space d) (r : ∀ i, S i) =>
    W (z,fun i => (refs i).run (refState i h,r i))
  let run := fun T₀ : H×T =>
    let h := T₀.1
    let N₀ := T₀.2.1.1.1
    let r := T₀.2.1.1.2
    let G := T₀.2.1.2
    let outsNoise := T₀.2.2
    let p := (X h N₀ r,G)
    sourceReturnProjection (s*A) d N ((Ψ h p).2,fun i => (outs i).run (outState i (h,p),outsNoise i))
  have hg : IsProbabilityMeasure g := by dsimp [g]; infer_instance
  have hν (i) : IsProbabilityMeasure (ν i) := (refs i).lawProb
  have hνout (i) : IsProbabilityMeasure (νout i) := (outs i).lawProb
  have hPr : IsProbabilityMeasure mTape := by dsimp [mTape]; infer_instance
  let Cref := fun i (t : H×Space d) (u : S i) => (refs i).run (refState i t.1,u)
  let Cout := fun i (t : H×(Space d×Space d)) (u : O i) => (outs i).run (outState i t,u)
  have hRefM (i) : Measurable (Function.uncurry (Cref i)) :=
    (refs i).runMeasurable.comp (((hr i).comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
  have hOutM (i) : Measurable (Function.uncurry (Cout i)) :=
    (outs i).runMeasurable.comp (((ho i).comp measurable_fst).prodMk measurable_snd)
  have hRef (t : H×Space d) (i) : (ν i).map (Cref i t)=g := (refs i).normalized (refState i t.1)
  have hOut (t : H×(Space d×Space d)) (i) : (νout i).map (Cout i t)=g :=
    (outs i).normalized (outState i t)
  let flat := fun t : (((H×Space d)×(∀ i,S i))×Space d)×(∀ i,O i) =>
    let h := t.1.1.1.1
    let p := (X h t.1.1.1.2 t.1.1.2,t.1.2)
    (h,sourceReturnProjection (s*A) d N ((Ψ h p).2,fun i => Cout i (h,p) (t.2 i)))
  have hW : Measurable W := by
    unfold W packingWithFirst
    exact (ContinuousLinearMap.continuous _).measurable.comp
      ((measurable_blockPacking _ _).comp (MeasurableEquiv.piFinSuccAbove _ _).symm.measurable)
  have hFlat : Measurable flat := by
    have h₁ : Measurable (fun t : (((H×Space d)×(∀ i,S i))×Space d)×(∀ i,O i) => t.1.1.1) :=
      (measurable_fst.comp measurable_fst).comp measurable_fst
    have hX : Measurable (fun t : (((H×Space d)×(∀ i,S i))×Space d)×(∀ i,O i) =>
        X t.1.1.1.1 t.1.1.1.2 t.1.1.2) := by
      apply hW.comp ((measurable_snd.comp h₁).prodMk _)
      apply Measurable.of_eval
      intro i
      exact (hRefM i).comp (h₁.prodMk (((measurable_pi_apply i).comp measurable_snd).comp
        (measurable_fst.comp measurable_fst)))
    have hp : Measurable (fun t : (((H×Space d)×(∀ i,S i))×Space d)×(∀ i,O i) =>
        (t.1.1.1.1,(X t.1.1.1.1 t.1.1.1.2 t.1.1.2,t.1.2))) :=
      (measurable_fst.comp h₁).prodMk (hX.prodMk (measurable_snd.comp measurable_fst))
    apply (measurable_fst.comp h₁).prodMk
    apply (measurable_sourceReturnProjection _ _ _).comp
    apply (measurable_snd.comp (hΨ.comp hp)).prodMk
    apply Measurable.of_eval
    intro i
    exact (hOutM i).comp (hp.prodMk ((measurable_pi_apply i).comp measurable_snd))
  let e : ((((H×Space d)×(∀ i,S i))×Space d)×(∀ i,O i)) ≃ᵐ H×T := centerAssoc
  have hFlatRun : (Prod.snd ∘ flat) ∘ e.symm = run := rfl
  have hm : Measurable run := by
    rw [← hFlatRun]
    exact (measurable_snd.comp hFlat).comp e.symm.measurable
  refine { Tape := T, law := mTape, run := run, runMeasurable := hm, normalized := ?_ }
  intro h
  let η := Measure.dirac h
  have hη : IsProbabilityMeasure η := by dsimp [η]; infer_instance
  have hel := (centerAssoc_preserves η g (Measure.pi ν) g (Measure.pi νout)).symm e
  have hJoint := source_auxiliary_from_raw_groups η live hA hK hdy hcut hd ν Cref hRefM
    (Filter.Eventually.of_forall hRef) νout Ψ hΨ (Filter.Eventually.of_forall hSkew)
    Cout hOutM (Filter.Eventually.of_forall hOut)
  have hj : ((((η.prod g).prod (Measure.pi ν)).prod g).prod (Measure.pi νout)).map flat =
      η.prod g := hJoint
  have hn := congrArg (Measure.map Prod.snd) hj
  rw [Measure.map_map measurable_snd hFlat,Measure.map_snd_prod,measure_univ,one_smul] at hn
  change Measure.map (run ∘ Prod.mk h) mTape = g
  rw [← Measure.map_map hm measurable_prodMk_left,← Measure.dirac_prod,← hFlatRun,
    ← Measure.map_map (measurable_snd.comp hFlat) e.symm.measurable,hel.map_eq]
  exact hn

end
end ColdStartV13.VisitNormalizedProgram
