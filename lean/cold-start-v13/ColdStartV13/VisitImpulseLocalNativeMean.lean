import ColdStartV13.VisitImpulseLocalInstantaneous

namespace ColdStartV13.VisitImpulseLocalNativeMean
open Set Filter MeasureTheory ContinuousLinearMap
open ColdStartV13.ComparisonTableTree ColdStartV13.LocalZeroGainBlock ColdStartV13.LocalZeroGainLag
open ColdStartV13.VisitImpulsePhysicalFibreDefect ColdStartV13.VisitImpulsePhi0Frozen
open ColdStartV13.VisitImpulseLocalClockRate ColdStartV13.VisitImpulseArrayClockPair
open ColdStartV13.VisitImpulseRawClockIBP ColdStartV13.VisitImpulseClockWeightedSkew
open ColdStartV13.VisitImpulseClockMeasurable ColdStartV13.ClockWeightedDivergence
open ColdStartV13.ClockLagDifferential
open scoped NNReal Topology
noncomputable section

variable {X I : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [Fintype I]
variable {p : ℕ} {q L r : ℝ}
local notation "B" => X×X

/-- Instantaneous Eq.(lag) for the literal Φ⁰ after dividing out its
own variable skew under one genuine physical fibre law. The output
field tested is precisely the original Δ=Θ̇−DΘ(δK). Quantitative
clock integrability inputs are individually named, rather than
replacing the instantaneous score by an assumed bound. -/
theorem local_clock (m : Measure B) [m.IsAddHaarMeasure] (F : Frame p q L X) (hr : 0<r) (hr₁ : r≤1)
    (x : X) {u : ℝ} (hu : u∈Ioo (0:ℝ) 1) {k : ℝ≥0} (hk : k<1)
    (hLip : ∀ t∈Icc (0:ℝ) 1,LipschitzWith k (correction F hr hr₁ t))
    (hF : ∀ t : ℝ,0<t→t≤1→ContDiff ℝ 2 (F.force t))
    (e : I→B) (K : I→I→B→ℝ) (hK : ∀ i j,ContDiff ℝ 1 (K i j))
    (hAnti : ∀ i j z,K i j z = -K j i z)
    (U : B→ℝ) (hU : ContDiff ℝ 2 U) (pA : B→B→L[ℝ]ℝ)
    (hpA : ∀ z,fderiv ℝ U z=referenceCovector z-pA z)
    (hZ : Integrable (fun z=>Real.exp (-U z)) m) :
    let Θ := fun z=>phi0 F hr hr₁ u (x,z)
    let W := fun z=>∑ i,rates p q L r u i • injections F hr hr₁ i x z
    let J := fun z=>Ring.inverse (fderiv ℝ Θ z)
    let V := fun z=>J z (W z)
    let S := velocity e U K
    let Δ := fun z=>W z-fderiv ℝ Θ z (S z)
    let V₀ := fun z=>J z (Δ z)
    let φ := fun z=>referencePotential (Θ z)-U z-Real.log (fderiv ℝ Θ z).det
    let hhat := fun z v=>referenceCovector (Θ z) v-referenceCovector z v-
      weightedAdjointPair (referenceCovector z) (pA z) (fun z=>J z-1) z v
    let l := law m U
    let j := fun a : ℝ×B=>VisitImpulsePhysicalFibreDefect.defect F hr hr₁ a.1 (x,a.2)
    let j' := fun a : ℝ×B=>deriv (fun t=>j (t,a.2)) a.1
    ContDiff ℝ 2 φ →
    Measurable j →
    Differentiable ℝ V →
    MemLp (fderiv ℝ U) 2 l →
    MemLp V 2 l →
    Integrable (fun z=>‖fderiv ℝ V z‖) l →
    Integrable (divergence V) l →
    Integrable (fun z=>fderiv ℝ U z (V z)) l →
    Integrable (fun z=>fderiv ℝ φ z (V₀ z)) l →
    Integrable (fun z=>fderiv ℝ φ z (S z)) l →
    (∀ i j,Integrable (fun z=>fderiv ℝ φ z (e i)*K i j z) l) →
    ∀ (D : B→ℝ), Integrable D l →
      (∀ᵐ z ∂l,∀ t∈Icc (0:ℝ) 1,‖j' (t,z)‖≤D z) →
      Integrable (fun z=>j (u,z)) l →
      HasDerivAt (fun t=>∫ z,j (t,z) ∂l)
        (∫ z,pA z (Δ z)+hhat z (Δ z) ∂l) u := by
  intro Θ W J V S Δ V₀ φ hhat l j j' hφ hMeas hV hU₂ hV₂ hDV hDiv hUV hV₀ hS hM D hD hB hj
  have hF₁ (t : ℝ) (h₁ : 0<t) (h₂ : t≤1) : ContDiff ℝ 1 (F.force t) :=
    (hF t h₁ h₂).of_le (by norm_num)
  have inv_at (z : B) (A : B≃L[ℝ]B) (hA : A.toContinuousLinearMap=fderiv ℝ Θ z) :
      J z=A.symm.toContinuousLinearMap := by
    have ha : A.toContinuousLinearMap*A.symm.toContinuousLinearMap=1 := by
      apply ContinuousLinearMap.ext
      intro b
      exact A.apply_symm_apply b
    have hb : A.symm.toContinuousLinearMap*A.toContinuousLinearMap=1 := by
      apply ContinuousLinearMap.ext
      intro b
      exact A.symm_apply_apply b
    let E : (B→L[ℝ]B)ˣ := ⟨A,A.symm,ha,hb⟩
    change Ring.inverse (fderiv ℝ Θ z)=_
    rw [←hA,show A.toContinuousLinearMap=(E : B→L[ℝ]B) from rfl,Ring.inverse_unit]
    rfl
  have hT (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (z : B) :
      HasDerivAt (fun s=>j (s,z)) (j' (t,z)) t := by
    obtain ⟨hΘ,A,hA,_hN,hP⟩ := VisitImpulseFibreInverse.native_local F hr hr₁ t (hLip t ht) hk hF x z
    have H := pointwise F hr hr₁ x t z U ((hU.differentiable (by norm_num)) z) hF₁
      A hΘ.contDiffAt hA.symm hP
    change HasDerivAt (fun s=>VisitImpulsePhysicalFibreDefect.defect F hr hr₁ s (x,z))
      (deriv (fun s=>VisitImpulsePhysicalFibreDefect.defect F hr hr₁ s (x,z)) t) t
    exact H.differentiableAt.hasDerivAt
  have hdt := local_mean l j j' hMeas (Icc (0:ℝ) 1) measurableSet_Icc
    (Icc_mem_nhds hu.1 hu.2) ⟨hu.1.le,hu.2.le⟩ hT D hD hB hj
  have hCut := cancels m e U φ K (hU.of_le (by norm_num)) hφ hK hAnti hZ hS hM
  have hl (z : B) : j' (u,z)=fderiv ℝ φ z (V₀ z+S z)+
      fderiv ℝ U z (V z)-divergence V z := by
    obtain ⟨hΘ,A,hA,_hN,hP⟩ := VisitImpulseFibreInverse.native_local F hr hr₁ u
      (hLip u ⟨hu.1.le,hu.2.le⟩) hk hF x z
    have H := pointwise F hr hr₁ x u z U ((hU.differentiable (by norm_num)) z) hF₁
      A hΘ.contDiffAt hA.symm hP
    have hJ := inv_at z A hA
    have hS' : J z (fderiv ℝ Θ z (S z))=S z := by rw [←hA,hJ];exact A.symm_apply_apply _
    have hW : V₀ z+S z=V z := by
      change J z (W z-fderiv ℝ Θ z (S z))+S z=J z (W z)
      rw [map_sub,hS',sub_add_cancel]
    rw [hW]
    exact H.deriv
  have he := mean_conversion m U φ (hU.differentiable (by norm_num)) V V₀ S hV
    (fun z=>j' (u,z)) hZ hU₂ hV₂ hDV hDiv hUV hV₀ hS hCut (ae_of_all _ hl)
  have hPay (z : B) : fderiv ℝ φ z (V₀ z)=pA z (Δ z)+hhat z (Δ z) := by
    obtain ⟨_hΘ,A,hA,_hN,hP⟩ := VisitImpulseFibreInverse.native_local F hr hr₁ u
      (hLip u ⟨hu.1.le,hu.2.le⟩) hk hF x z
    have hJ := inv_at z A hA
    have hU' : HasFDerivAt U (referenceCovector z-pA z) z :=
      hpA z ▸ ((hU.differentiable (by norm_num)) z).hasFDerivAt
    have hV₀' : V₀ z=A.symm (Δ z) := by change J z (Δ z)=_; rw [hJ];rfl
    rw [hV₀']
    exact tested F hr hr₁ u (hLip u ⟨hu.1.le,hu.2.le⟩) hk hF x z (Δ z) (pA z) U hU' A hA.symm hP
  rw [he,integral_congr_ae (ae_of_all _ hPay)] at hdt
  exact hdt

end
end ColdStartV13.VisitImpulseLocalNativeMean
#print axioms ColdStartV13.VisitImpulseLocalNativeMean.local_clock

