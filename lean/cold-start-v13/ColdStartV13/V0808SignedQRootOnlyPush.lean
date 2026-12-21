import ColdStartV13.V0808SignedQRootPairLaw
import ColdStartV13.V0808InitialRootReadLaw
import ColdStartV13.VisitEdropInitialSignedSetupCore
import ColdStartV13.VisitInitialEntropyRawFibre

/-! Exact change of the initial marked array. The ROOT observation stays
at the same length and precision; only unused local labels are set to
zero. Compare the two *reads*, not the ambient arrays or derivatives. -/
namespace ColdStartV13.V0808SignedQRootOnlyPush
open Set MeasureTheory ProbabilityTheory
open VisitArrayConditioning VisitSparePhysical VisitCoefficientPhysicalPath
open VisitInitialEntropyRawFibre VisitEdropInitialSignedSetup
open ComparisonPhysicalDraws (readBlock)
open VisitNativeAncestralDensity VisitReducedInitialRow VisitSubarrayCoordinates
open VisitCoefficientSourceBochner VisitRetainedArrayBayes VisitCoefficientReadJets
open V0808InitialRootReadLaw VisitTerminalAllLabels
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open scoped ENNReal
noncomputable section
variable {d h m : ℕ}
local notation "X" => Space d

def column (q : Setup d h) : Fin q.n → ℝ :=
  VisitReducedArrayGainGeometry.reduced q.a onlyRoot

def observed (q : Setup d h) : Fin (q.n+1) → ℝ :=
  observedColumn (spareCompletion (column q)) (Fin.last q.n) (precisionGain q.w)

def source (q : Setup d h) : Measure q.M :=
  rawLaw q.C.frame q.depth q.ξ q.history q.jstep (h+1) q.nw q.time
    q.g₁ q.g₂ (paths q.C.p h) onlyRoot q.w

def read (b : Fin (m+1) → ℝ) (y : State d (m+1)) : X × (X × X) :=
  (y.1, (readBlock 0 y.2, (lift b).adjoint y.2))

theorem read_measurable (b : Fin (m+1) → ℝ) : Measurable (read (d:=d) b) :=
  measurable_fst.prodMk (((readBlock (d:=d) (0 : Fin (m+1))).continuous.measurable.comp measurable_snd).prodMk
    ((lift b).adjoint.continuous.measurable.comp measurable_snd))

theorem actual (q : Setup d h) (hξ : 0 < q.ξ) (hw : 10 ≤ q.w) :
    (source q).map (read (observed q)) = q.law.map (read q.b) := by
  let β := precisionGain q.w
  let a := column q
  let b := observed q
  let R := read (d:=d) b
  let S := read (d:=d) q.b
  let i : Fin q.n := ⟨0, by simp [Setup.n,paddedRows]⟩
  obtain ⟨hb,hlo,_⟩ := precisionGain_bounds hw
  have hβ : β^2 < 1 := by
    change (Real.sqrt (q.w/(1+q.w)))^2 < 1
    rw [Real.sq_sqrt (div_nonneg (by linarith) (by linarith)),div_lt_one₀ (by linarith)]
    linarith
  have hζ (i : Fin q.n) : 0 ≤ @onlyRoot q.n i ∧ @onlyRoot q.n i ≤ 1 := by
    unfold onlyRoot
    split_ifs <;> norm_num
  have hMass : mass q.a ≤ 1/128 := paddedCoeff_mass q.C.p (h+1) q.nw q.C.p1 q.g₁ q.g₂
  have hMass' : mass a ≤ 1/128 :=
    (VisitReducedArrayGainGeometry.reduced_mass q.a onlyRoot (fun j=>(hζ j).1)
      (fun j=>(hζ j).2)).trans hMass
  have hA : mass q.a ≤ β^2 := hMass.trans (by linarith)
  have hR : mass a ≤ β^2 := hMass'.trans (by linarith)
  have hAxis (c : Fin q.n→ℝ) (hc : mass c < 1) :
      axis (d:=d) β (full β c) = lift (observedColumn (spareCompletion c) (Fin.last q.n) β) := by
    unfold axis
    congr 1
    funext j
    rw [← congrFun (observed_full c hc hb) j, mul_div_cancel_left₀ _ hb.ne']
  have hRoot : full β a (0 : Fin (q.n+1)) = full β q.a 0 := by
    have hi : i.castSucc = (0 : Fin (q.n+1)) := Fin.ext rfl
    simp only [← hi, full, Fin.lastCases_castSucc]
    change onlyRoot i * q.a i = q.a i
    simp [onlyRoot,i]
  have hPair (x : X) :
      ((sourceRetainedJoint (q.phase.condKernel x) (lift b) β).fst).map
        (fun y => (R (x,y)).2) =
      ((sourceRetainedJoint (q.phase.condKernel x) (lift q.b) β).fst).map
        (fun y => (S (x,y)).2) := by
    have he := V0808SignedQRootPairLaw.retained (q.phase.condKernel x)
      (0 : Fin (q.n+1)) (0 : Fin (q.n+1)) (β:=β) hb hβ (full β a) (full β q.a)
      (fixed_norm β a hR) (fixed_norm β q.a hA) hRoot
    have hB₁ : axis (d:=d) β (full β a) = lift b := hAxis a (hMass'.trans_lt (by norm_num))
    have hB₂ : axis (d:=d) β (full β q.a) = lift q.b := hAxis q.a (hMass.trans_lt (by norm_num))
    have hN₁ : normalizedRead (d:=d) β (full β a) = (lift b).adjoint := by
      rw [← axis_read, hB₁]
    have hN₂ : normalizedRead (d:=d) β (full β q.a) = (lift q.b).adjoint := by
      rw [← axis_read, hB₂]
    unfold V0808SignedQRootPairLaw.pairRead at he
    rw [hN₁,hN₂,hB₁,hB₂] at he
    exact he
  apply Measure.ext_of_lintegral
  intro T hT
  have hTR : Measurable (T ∘ R) := hT.comp (read_measurable b)
  have hTS : Measurable (T ∘ S) := hT.comp (read_measurable q.b)
  have hRight := VisitInitialEntropyRawFibre.actual q.C.frame q.depth hξ q.history q.jstep
    (h+1) q.nw q.time q.C.p1 q.g₁ q.g₂ (paths q.C.p h) (paths_inj q.C.p h)
    q.ζ (fun _=>zero_le_one) (fun _=>le_rfl) hw (T ∘ S) hTS
  have hLeft := VisitInitialEntropyRawFibre.actual q.C.frame q.depth hξ q.history q.jstep
    (h+1) q.nw q.time q.C.p1 q.g₁ q.g₂ (paths q.C.p h) (paths_inj q.C.p h)
    onlyRoot (fun j=>(hζ j).1) (fun j=>(hζ j).2) hw (T ∘ R) hTR
  change (∫⁻ z,T (R z) ∂source q) = ∫⁻ x,∫⁻ y,T (R (x,y))
    ∂((sourceRetainedJoint (q.phase.condKernel x) (lift b) β).fst) ∂q.phase.fst at hLeft
  change (∫⁻ z,T (S z) ∂q.law) = ∫⁻ x,∫⁻ y,T (S (x,y))
    ∂((sourceRetainedJoint (q.phase.condKernel x) (lift q.b₀) β).fst) ∂q.phase.fst at hRight
  rw [q.same_column] at hRight
  rw [lintegral_map hT (read_measurable b), lintegral_map hT (read_measurable q.b),hLeft,hRight]
  apply lintegral_congr
  intro x
  have hx : Measurable (fun z : X×X => T (x,z)) :=
    hT.comp (measurable_const.prodMk measurable_id)
  have hRme : Measurable (fun y : ArraySpace (q.n+1) d => (R (x,y)).2) :=
    measurable_snd.comp ((read_measurable b).comp (measurable_const.prodMk measurable_id))
  have hSme : Measurable (fun y : ArraySpace (q.n+1) d => (S (x,y)).2) :=
    measurable_snd.comp ((read_measurable q.b).comp (measurable_const.prodMk measurable_id))
  have h := congrArg (fun ρ : Measure (X×X) => ∫⁻ z,T (x,z) ∂ρ) (hPair x)
  rw [lintegral_map hx hRme,lintegral_map hx hSme] at h
  exact h

end
end ColdStartV13.V0808SignedQRootOnlyPush
#assert_standard_axioms ColdStartV13.V0808SignedQRootOnlyPush.actual
#print axioms ColdStartV13.V0808SignedQRootOnlyPush.actual
