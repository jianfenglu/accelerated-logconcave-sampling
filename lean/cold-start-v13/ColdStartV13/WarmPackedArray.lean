import ColdStartV13.WarmBlockReassociate
import ColdStartV13.VisitGaussianBlocks
import ColdStartV13.WarmHistoryKernel
import ColdStartV13.Reuse.Samplinglib.RadonNikodym

/-! Reassociate genuine packed physical inputs with their retained local
pair, and identify the resulting conditional history kernel exactly. -/
namespace ColdStartV13.WarmPackedArray
open MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.WarmBlockReassociate ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitGaussianBlocks ColdStartV13.WarmHistoryKernel
open ColdStartV13.WarmClockFibre ColdStartV13.LocalZeroGainRN
open ColdStartV13.Reuse.Samplinglib.RadonNikodym
open scoped ProbabilityTheory ENNReal
noncomputable section
variable {H : Type*} [MeasurableSpace H]
variable {m d : ℕ}

def packRows (m d : ℕ) : (Fin m→Space d) ≃ᵐ ArraySpace m d where
  toFun := blockPacking
  invFun := fun a i => toLp 2 (fun j => a (i,j))
  left_inv a := by
    funext i
    ext j
    rfl
  right_inv a := by
    ext j
    rfl
  measurable_toFun := measurable_blockPacking m d
  measurable_invFun := by
    apply Measurable.of_eval
    intro i
    apply (show Measurable (toLp 2 : (Fin d→ℝ)→Space d) by fun_prop).comp
    exact Measurable.of_eval (fun j => by fun_prop)

def packedSplit (iG : Fin (m+2)) (iW : Fin (m+1)) :
    H×ArraySpace (m+2) d ≃ᵐ (H×(Fin m→Space d))×(Space d×Space d) :=
  ((MeasurableEquiv.refl H).prodCongr ((packRows (m+2) d).symm.trans (splitRows iG iW))).trans
    MeasurableEquiv.prodAssoc.symm

theorem packedSplit_standard (σ : Measure H) [SFinite σ] (iG : Fin (m+2)) (iW : Fin (m+1)) :
    MeasurePreserving (packedSplit (d:=d) (H:=H) iG iW)
      (σ.prod (stdGaussian (ArraySpace (m+2) d)))
      ((σ.prod (Measure.pi (fun _ : Fin m=>stdGaussian (Space d)))).prod (reference (Space d))) := by
  let : IsProbabilityMeasure (reference (Space d)) := by unfold reference; infer_instance
  let γ := stdGaussian (Space d)
  let ρ := Measure.pi (fun _ : Fin m => γ)
  have hpack : MeasurePreserving (packRows (m+2) d) (Measure.pi (fun _ : Fin (m+2)=>γ))
      (stdGaussian (ArraySpace (m+2) d)) :=
    ⟨(packRows _ _).measurable,packed_blocks_stdGaussian _ _⟩
  have h1 := (hpack.symm (packRows (m+2) d))
  have h2 := (splitRows_standard (d:=d) iG iW).comp h1
  exact ((measurePreserving_prodAssoc σ ρ (reference (Space d))).symm MeasurableEquiv.prodAssoc).comp
    ((MeasurePreserving.id σ).prod h2)

theorem packedSplit_read (k : Fin (m+2)→ℝ) (iG : Fin (m+2)) (iW : Fin (m+1))
    (hW : k (iG.succAbove iW)=0) (u : H×ArraySpace (m+2) d) :
    (lift k).adjoint u.2 =
      gainRead (prefixRead k iG iW (packedSplit iG iW u).1.2) (k iG) (packedSplit iG iW u).2 := by
  have h := retained_read_split k iG iW ((packRows (m+2) d).symm u.2) hW
  change (lift k).adjoint ((packRows (m+2) d) ((packRows (m+2) d).symm u.2)) = _ at h
  rw [MeasurableEquiv.apply_symm_apply] at h
  exact h

set_option maxHeartbeats 1000000 in
theorem physical_array_given_remaining (σ : Measure H) [SFinite σ]
    (k : Fin (m+2)→ℝ) (iG : Fin (m+2)) (iW : Fin (m+1))
    (hW : k (iG.succAbove iW)=0)
    (ell : H→Space d→ℝ) (he : Measurable (Function.uncurry ell))
    (hz : ∀ h : H×(Fin m→Space d),
      Integrable (fun a => Real.exp (ell h.1 (gainRead (prefixRead k iG iW h.2) (k iG) a)))
        (reference (Space d))) :
    let η := (σ.prod (stdGaussian (ArraySpace (m+2) d))).withDensity
      (fun u => ENNReal.ofReal (Real.exp (ell u.1 ((lift k).adjoint u.2))))
    let φ := packedSplit (d:=d) (H:=H) iG iW
    let lawSplit := η.map φ
    let EK := historyKernel (fun h => ell h.1) (fun h => prefixRead k iG iW h.2) (k iG)
    lawSplit = lawSplit.fst ⊗ₘ EK := by
  intro η φ lawSplit EK
  let σ₀ := σ.prod (Measure.pi (fun _ : Fin m => stdGaussian (Space d)))
  let y := fun h : H×(Fin m→Space d) => prefixRead k iG iW h.2
  let L := fun h : H×(Fin m→Space d) => ell h.1
  let f := fun u : H×ArraySpace (m+2) d => ENNReal.ofReal (Real.exp (ell u.1 ((lift k).adjoint u.2)))
  have hm : Measurable f :=
    (he.comp (measurable_fst.prodMk ((lift k).adjoint.continuous.measurable.comp measurable_snd))).exp.ennreal_ofReal
  have hy : Measurable y := by
    unfold y prefixRead
    refine Finset.measurable_sum _ (fun j _ => ?_)
    fun_prop
  have hL : Measurable (Function.uncurry L) :=
    he.comp (measurable_fst.fst.prodMk measurable_snd)
  have hhM := logWeight_measurable L y (k iG) hL hy
  have hz' (h : H×(Fin m→Space d)) : Integrable (fun a => Real.exp (logWeight L y (k iG) (h,a))) (reference (Space d)) :=
    hz h
  have hLaw : lawSplit = sourceLaw σ₀ L y (k iG) := by
    change ((σ.prod (stdGaussian (ArraySpace (m+2) d))).withDensity f).map φ = _
    rw [measurableEquiv_map_withDensity φ _ hm,(packedSplit_standard σ iG iW).map_eq]
    unfold sourceLaw
    congr 1
    funext t
    have ht : (φ.symm t).1=t.1.1 := by
      have heq := congrArg (fun p => p.1.1) (MeasurableEquiv.apply_symm_apply φ t)
      exact heq
    unfold f logWeight L y
    rw [ht,packedSplit_read k iG iW hW (φ.symm t)]
    change _ = ENNReal.ofReal (Real.exp (ell t.1.1 (gainRead (prefixRead k iG iW t.1.2) (k iG) t.2)))
    change ENNReal.ofReal (Real.exp (ell t.1.1
      (gainRead (prefixRead k iG iW (φ (φ.symm t)).1.2) (k iG) (φ (φ.symm t)).2))) = _
    rw [MeasurableEquiv.apply_symm_apply]
  rw [hLaw]
  exact sourceLaw_disintegrates σ₀ L y (k iG) hhM hz'

end
end ColdStartV13.WarmPackedArray
