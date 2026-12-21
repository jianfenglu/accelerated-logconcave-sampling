import ColdStartV13.VisitShiftVariance
import ColdStartV13.VisitAdaptiveIndependence

/-! The independent vector marginals produced by the adaptive child-law
bridge assemble into the standard matrix Gaussian for the exact source
reference and output projections. -/
namespace ColdStartV13.VisitGaussianBlocks

open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitShiftVariance
open ColdStartV13.VisitController ColdStartV13.VisitStorageBridge
open ColdStartV13.VisitAdaptiveIndependence
open MeasureTheory ProbabilityTheory WithLp

noncomputable section

def blockPacking {m d : ℕ} (z : Fin m → Space d) : ArraySpace m d :=
  toLp 2 (fun ij => z ij.1 ij.2)

theorem measurable_blockPacking (m d : ℕ) : Measurable (blockPacking (m:=m) (d:=d)) := by
  unfold blockPacking
  refine (show Measurable (toLp 2 : ((Fin m × Fin d) → ℝ) → ArraySpace m d) by fun_prop).comp ?_
  apply Measurable.of_eval
  intro i
  exact (show Measurable (fun x : Space d => x i.2) by fun_prop).comp (measurable_pi_apply i.1)

theorem packed_blocks_stdGaussian (m d : ℕ) :
    (Measure.pi (fun _ : Fin m => stdGaussian (Space d))).map blockPacking =
      stdGaussian (ArraySpace m d) := by
  let g := gaussianReal 0 1
  let wrap : (Fin m → (Fin d → ℝ)) → (Fin m → Space d) := fun x i => toLp 2 (x i)
  let unpack := (MeasurableEquiv.curry (Fin m) (Fin d) ℝ).symm
  have hWrap : MeasurePreserving wrap (Measure.pi (fun _ : Fin m => Measure.pi (fun _ : Fin d => g)))
      (Measure.pi (fun _ : Fin m => stdGaussian (Space d))) := by
    refine measurePreserving_pi _ _ (f:=fun _ => toLp 2) (fun _ => ⟨by fun_prop, ?_⟩)
    exact map_pi_eq_stdGaussian
  have hUnpack :
      (Measure.pi (fun _ : Fin m => Measure.pi (fun _ : Fin d => g))).map unpack =
        Measure.pi (fun _ : Fin m × Fin d => g) := by
    simpa only [Measure.infinitePi_eq_pi] using
      (Measure.infinitePi_map_curry_symm (ι:=Fin m) (κ:=Fin d) (fun _ _ => g))
  have hComp : blockPacking ∘ wrap = (toLp 2) ∘ unpack := rfl
  rw [← hWrap.map_eq,Measure.map_map (measurable_blockPacking m d) hWrap.measurable,
    hComp,← Measure.map_map (by fun_prop) unpack.measurable,hUnpack,map_pi_eq_stdGaussian]

def packingWithFirst {m d : ℕ} (x : Space d × (Fin m → Space d)) : ArraySpace (m+1) d :=
  blockPacking ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => Space d) 0).symm x)

theorem joint_blocks_stdGaussian (m d : ℕ) :
    Measure.map (packingWithFirst (m:=m) (d:=d))
      ((stdGaussian (Space d)).prod (Measure.pi (fun _ : Fin m => stdGaussian (Space d)))) =
      stdGaussian (ArraySpace (m+1) d) := by
  let g := stdGaussian (Space d)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => Space d) 0
  have he : MeasurePreserving e (Measure.pi (fun _ : Fin (m+1) => g))
      (g.prod (Measure.pi (fun _ : Fin m => g))) :=
    measurePreserving_piFinSuccAbove (fun _ => g) 0
  change (g.prod (Measure.pi (fun _ : Fin m => g))).map (blockPacking ∘ e.symm) = _
  rw [← Measure.map_map (measurable_blockPacking (m+1) d) e.symm.measurable, (he.symm e).map_eq]
  exact packed_blocks_stdGaussian (m+1) d

/-- Innovation plus independently normalized reference returns at a
real live row gives the source standardized fresh shift. -/
theorem live_shift_from_independent_blocks {A K s d n : ℕ} {cfg : Config (s*A) d}
    (live : Live A K s d n cfg) (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s)
    (hcut : A^2≤K) (hd : n+1<K/2) :
    let g := stdGaussian (Space d)
    Measure.map (referenceProjection (Precision.q A K) (K/2-(n+2)) cfg ∘ packingWithFirst)
      (g.prod (Measure.pi (fun _ : Fin cfg.row.refs.length => g))) = g := by
  intro g
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (cfg.row.refs.length+1) => Space d) 0
  have hp : Measurable (packingWithFirst (m:=cfg.row.refs.length) (d:=d)) :=
    (measurable_blockPacking _ _).comp e.symm.measurable
  rw [← Measure.map_map (by fun_prop) hp,joint_blocks_stdGaussian]
  exact live_shift_standard live hA hK hdy hcut hd

/-- At the auxiliary clock, conditional normalized output returns
are independent of the exact Gaussian clock gain, so the actual
variance-recurrence linear combination is standard. -/
theorem source_return_from_independent_blocks (p d n : ℕ) :
    let g := stdGaussian (Space d)
    let σ := ForceTree.noiseVariance (outputWeight p) n
    Measure.map ((lift (returnWeights (outputWeight p) σ)).adjoint ∘ packingWithFirst)
      (g.prod (Measure.pi (fun _ : VisitGrid.Clock p => g))) = g := by
  intro g σ
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (((2^p)^2+1)+1) => Space d) 0
  have hp : Measurable (packingWithFirst (m:=((2^p)^2+1)) (d:=d)) :=
    (measurable_blockPacking _ _).comp e.symm.measurable
  rw [← Measure.map_map (by fun_prop) hp,joint_blocks_stdGaussian]
  exact source_return_standard n


def sourceReturnProjection (p d n : ℕ) :
    Space d × (VisitGrid.Clock p → Space d) → Space d :=
  (lift (returnWeights (outputWeight p) (ForceTree.noiseVariance (outputWeight p) n))).adjoint ∘
    packingWithFirst

theorem measurable_sourceReturnProjection (p d n : ℕ) :
    Measurable (sourceReturnProjection p d n) := by
  unfold sourceReturnProjection packingWithFirst
  exact (show Measurable (lift
    (returnWeights (outputWeight p) (ForceTree.noiseVariance (outputWeight p) n))).adjoint by fun_prop).comp
      ((measurable_blockPacking _ _).comp (MeasurableEquiv.piFinSuccAbove _ _).symm.measurable)

/-- One step of the conditional normalized-return induction. Given a
fresh calibrated (W,G) product and fresh disjoint output tapes, arbitrary
clock-dependent output entry states are allowed. The exact skew flow
may vary with the whole entry history, but it must jointly be measurable
and preserve the displayed Gaussian pair at that history. -/
theorem source_one_auxiliary_joint {H : Type*} [MeasurableSpace H] (μ : Measure H) [SFinite μ]
    (p d n : ℕ) {S : VisitGrid.Clock p → Type*} [∀ i, MeasurableSpace (S i)]
    (ν : ∀ i, Measure (S i)) [∀ i, IsProbabilityMeasure (ν i)]
    (Ψ : H → (Space d × Space d) → (Space d × Space d))
    (hΨ : Measurable (Function.uncurry Ψ))
    (hSkew : ∀ᵐ h ∂μ, Measure.map (Ψ h) ((stdGaussian (Space d)).prod (stdGaussian (Space d))) =
      (stdGaussian (Space d)).prod (stdGaussian (Space d)))
    (Cstar : ∀ i, (H × (Space d × Space d)) → S i → Space d)
    (hc : ∀ i, Measurable (Function.uncurry (Cstar i)))
    (hChild : ∀ᵐ t ∂(μ.prod ((stdGaussian (Space d)).prod (stdGaussian (Space d)))),
      ∀ i, Measure.map (Cstar i t) (ν i) = stdGaussian (Space d)) :
    let g := stdGaussian (Space d)
    Measure.map (fun t : (H × (Space d × Space d)) × (∀ i, S i) =>
      (t.1.1,sourceReturnProjection p d n ((Ψ t.1.1 t.1.2).2,fun i => Cstar i t.1 (t.2 i))))
      ((μ.prod (g.prod g)).prod (Measure.pi ν)) = μ.prod g := by
  intro g
  let Gstar := fun (h : H) (z : Space d × Space d) => (Ψ h z).2
  have hg : Measurable (Function.uncurry Gstar) := measurable_snd.comp hΨ
  have hG : ∀ᵐ h ∂μ, Measure.map (Gstar h) (g.prod g) = g := by
    filter_upwards [hSkew] with h hμ
    have hMeas : Measurable (Ψ h) := hΨ.comp measurable_prodMk_left
    change Measure.map (Prod.snd ∘ Ψ h) (g.prod g) = g
    rw [← Measure.map_map measurable_snd hMeas,hμ,Measure.map_snd_prod,measure_univ,one_smul]
  let F := fun t : (H × (Space d × Space d)) × (∀ i,S i) =>
    ((t.1.1,Gstar t.1.1 t.1.2),fun i => Cstar i t.1 (t.2 i))
  have hF : Measurable F := by
    apply ((measurable_fst.comp measurable_fst).prodMk (hg.comp measurable_fst)).prodMk
    apply Measurable.of_eval
    intro i
    exact (hc i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hFac := adaptive_clock_and_children μ (g.prod g) g ν (fun _ => g) Gstar hg hG Cstar hc hChild
  let e : ((H × Space d) × (VisitGrid.Clock p → Space d)) ≃ᵐ
      H × (Space d × (VisitGrid.Clock p → Space d)) := MeasurableEquiv.prodAssoc
  let R := Prod.map (id : H → H) (sourceReturnProjection p d n)
  have hr : Measurable R := measurable_id.prodMap (measurable_sourceReturnProjection p d n)
  change Measure.map ((R ∘ e) ∘ F) ((μ.prod (g.prod g)).prod (Measure.pi ν)) = _
  rw [← Measure.map_map (hr.comp e.measurable) hF, hFac,← Measure.map_map hr e.measurable]
  rw [(measurePreserving_prodAssoc μ g (Measure.pi (fun _ : VisitGrid.Clock p => g))).map_eq]
  change Measure.map (Prod.map id (sourceReturnProjection p d n))
    (μ.prod (g.prod (Measure.pi (fun _ : VisitGrid.Clock p => g)))) = _
  rw [← Measure.map_prod_map _ _ measurable_id (measurable_sourceReturnProjection p d n),Measure.map_id]
  exact congrArg (μ.prod ·) (source_return_from_independent_blocks p d n)


theorem pack_first_coord {m d : ℕ} (x : Space d × (Fin m → Space d)) (i : Fin d) :
    packingWithFirst x (0,i) = x.1 i := by
  change ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => Space d) 0).symm x) 0 i = _
  rw [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Equiv.coe_fn_mk,
    Fin.insertNth_apply_same]

theorem pack_tail_coord {m d : ℕ} (x : Space d × (Fin m → Space d)) (j : Fin m) (i : Fin d) :
    packingWithFirst x (j.succ,i) = x.2 j i := by
  change ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => Space d) 0).symm x) j.succ i = _
  rw [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Equiv.coe_fn_mk,
    ← Fin.succAbove_zero,Fin.insertNth_apply_succAbove]

theorem source_return_coordinate (p d n : ℕ) (G : Space d) (C : VisitGrid.Clock p → Space d)
    (i : Fin d) :
    let σ := ForceTree.noiseVariance (outputWeight p) n
    let σ' := ForceTree.noiseVariance (outputWeight p) (n+1)
    sourceReturnProjection p d n (G,C) i =
      ((∑ j : VisitGrid.Clock p, √σ*outputWeight p j*C j i)-G i)/√σ' := by
  intro σ σ'
  unfold sourceReturnProjection
  rw [Function.comp_apply,source_return_projection_coord,pack_first_coord]
  simp_rw [pack_tail_coord]
  rfl

end
end ColdStartV13.VisitGaussianBlocks
