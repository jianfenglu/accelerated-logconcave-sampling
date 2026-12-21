import ColdStartV13.V0808GainGridBareMotion
import ColdStartV13.VisitCoefficientNativeOmegaTonelli

/-! Exact positive Option energy, jointly measurable in clipped
survival length, true retained position and actual bracket precision. -/
namespace ColdStartV13.V0808GainGridOptionEnergyBorel
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGrid ColdStartV13.VisitProjectionWeights
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientRetainedRows
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientSplitArray ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.VisitCoefficientQuietDirections (chart)
open ColdStartV13.VisitCoefficientNativeTwoFields (Nrow rowMap)
open ColdStartV13.VisitCoefficientBlockExtraction (localP)
open ColdStartV13.ImplicitRowBlockLift (includeBlock)
open ColdStartV13.VisitFreshLiteralPair (correction)
open ColdStartV13.VisitFreshLocalRows (Times pairWeights)
open ColdStartV13.VisitScheduledPhysicalScore (physicalN)
open ColdStartV13.VisitStackAuxiliaryWeightedN (fittedRows physical_score)
open ColdStartV13.VisitLocalActualRayEnvelope (boxNode)
open ColdStartV13.V0808GainGridWideMark (energy pairTimes pairG₁ pairG₂ pair_disk)
open ColdStartV13.V0808GainGridBsrcAlign (Bsrc Vsrc pick)
open ColdStartV13.VisitCoefficientNativeOmegaTonelli (clipLen)
open scoped ContDiff ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X
local notation "W" => V (Option Bool×Fin d)

/-- Same native center_joint proof as the original signed Borel donor,
without separate Bochner-flow or skew dependencies. -/
theorem center_joint (C : Data d) (i : Root C.p) (a : Prefix C.p C.H) :
    Continuous (fun s : X×ArraySpace (Total C.p C.H+1) d=>
      center C.frame s.1 i.val (List.ofFn a.2) s.2) := by
  let Y := ArraySpace (Total C.p C.H+1) d
  let R := reads C.p C.H d
  let Q : X×Y→L[ℝ]Retained C.p C.H d:=keep.comp (ContinuousLinearMap.snd ℝ X Y)
  have hX : LipschitzWith 1 (Prod.fst : X×Y→X) := LipschitzWith.prod_fst
  obtain ⟨_,h⟩ := C.frame.physicalCenter_lipschitz hX
    (R.Z.lipschitzWith.comp Q.lipschitzWith)
    (fun k=>⟨_,(R.W k).lipschitzWith.comp Q.lipschitzWith⟩)
    (fun k=>⟨_,(R.G k).lipschitzWith.comp Q.lipschitzWith⟩) i.val (List.ofFn a.2)
  exact h.continuous

theorem continuous_pick (k : Option Bool×Fin d) : Continuous (pick k : X×B→ℝ) := by
  rcases k with ⟨_|k,j⟩
  · exact (PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin d=>ℝ) j).continuous.comp continuous_fst
  · cases k
    · exact (PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin d=>ℝ) j).continuous.comp continuous_snd.fst
    · exact (PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin d=>ℝ) j).continuous.comp continuous_snd.snd

theorem actual (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) (node : Option (Cube C.p)) (v₀ : Times) :
    let l := List.ofFn a.2
    let _r := radius C.q i.val l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    ∀(θ : X→B≃ᵐB) (_ : ∀ x z,θ x z=z+correction C.frame hr.1 hr.2 (pairTimes v₀ node) x z),
      Measurable (fun w : ℝ×(X×ℝ)=>energy C i a Λ ζ node v₀ θ 1
        (clipLen w.1) w.2.1 (max 10 w.2.2)) := by
  intro l r hr θ hθ
  let Y := ArraySpace (Total C.p C.H+1) d
  let j := nodeSlot C i a
  let g₁ := pairG₁ C.q node
  let g₂ := pairG₂ C.q C.L node
  let T := fun x=>chart C.frame r x i.val l j
  let P := localP (d:=d) j
  let F := physicalN none r (fittedRows C.frame hr.1 hr.2 0 (pairWeights C.p r C.q C.L (pairTimes v₀ node)))
  let B₀ := fun k x=>Bsrc C x r g₁ g₂ i.val l j θ k
  let N := fun k x=>Nrow (T x) P F k
  have h90 : 90≤C.A := by have := C.hA; omega
  obtain ⟨f,hf,hd,hiD⟩ := (physical_score h90 C.k16 rfl C.cut C.hk hr.1 hr.2 C.hU C.hsc
    C.hlip C.x₀ C.hmode (0:X) (pairTimes v₀ node) (0:W)).1
  have hF : ContDiff ℝ 2 F :=
    (VisitCoefficientScoreSmooth.physical none r _ f hf hd hiD).of_le (by simp)
  have hctr : Continuous (fun s : X×Y=>center C.frame s.1 i.val l s.2) := center_joint C i a
  have hT : Continuous (Function.uncurry T) := by
    change Continuous (fun s : X×Y=>
      includeBlock none (r⁻¹ • center C.frame s.1 i.val l s.2)+P s.2)
    exact ((includeBlock none).continuous.comp (hctr.const_smul r⁻¹)).add
      (P.continuous.comp continuous_snd)
  have hn (k) : Continuous (Function.uncurry (N k)) :=
    (rowMap P k).continuous.comp (hF.continuous.comp hT)
  have hv : Continuous (fun s : X×Y=>
      (center C.frame s.1 i.val l s.2,readBlock (noise j).castSucc s.2,readBlock (active j).castSucc s.2)) :=
    hctr.prodMk (((readBlock _).continuous.comp continuous_snd).prodMk
      ((readBlock _).continuous.comp continuous_snd))
  have hs := V0808GainGridBareMotion.smooth C hr.1 hr.2 (pair_disk C node) (pairTimes v₀ node) θ hθ
  have hb (k) : Measurable (Function.uncurry (B₀ k)) :=
    ((continuous_pick k).comp (hs.continuous.comp hv)).measurable
  have H := VisitCoefficientNativeOmegaTonelli.energy_meas C Λ ζ B₀ N hb hn
  have he (s : ℝ) : localRetained ζ j s 1=retained C.p C.H ζ s := by
    funext q
    simp only [localRetained,one_mul,ite_self]
  change Measurable (fun w : ℝ×(X×ℝ)=>
    VisitCoefficientInitialEndpoint.energyAt (Λ.condKernel w.2.1) (VisitCoefficientJointHessianPrice.gain (max 10 w.2.2))
      (full (VisitCoefficientJointHessianPrice.gain (max 10 w.2.2)) (localRetained ζ j (clipLen w.1) 1))
      (fun k=>B₀ k w.2.1) (fun k=>N k w.2.1))
  simp only [he]
  exact H

end
end ColdStartV13.V0808GainGridOptionEnergyBorel
