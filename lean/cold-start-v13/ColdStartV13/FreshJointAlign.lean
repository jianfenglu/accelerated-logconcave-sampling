import ColdStartV13.FreshJointMeasure
import ColdStartV13.GainJointSkewFlow
import ColdStartV13.GainForwardClock

/-! Select the actual joint skew aligned with the same ordered gain
tentatively used by the source row. -/
namespace ColdStartV13.FreshJointAlign
open Set MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.GainJointSkewFlow ColdStartV13.GainForwardClock
open ColdStartV13.GainSkewScalar ColdStartV13.GainTriangularC1
open ColdStartV13.GainActualForwardClock ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.FreshJointMeasure
open scoped NNReal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

set_option maxHeartbeats 500000 in
/-- The single Borel skew witness is aligned to the actual horizontal
gain by uniqueness, including when the external center is random. -/
theorem ordered_joint_align {U : E→ℝ} {κ a r s b e : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀≤U x) (hs : 0<s) (hs1 : s<1)
    (hsb : s<b) (he : 0<e) (δ : ℝ) (hδ : 0<δ)
    (A : ℝ→ℝ→E→E→E)
    (hA₀ : ∀ θ x w, A 0 θ x w=w) :
    let F := scaledPotential U a
    let μ := gibbs F
    let f := meanForce μ F
    let Γ := (stdGaussian E).prod (stdGaussian E)
    (∀ t∈Ioo (-b) b, ∀ θ, |θ|≤e → ∀ x w,
      HasDerivAt (fun y => A y θ x w)
        (-r • f (r*Real.sqrt (1-t^2-θ^2)) (x+(r*t) • A t θ x w)) t) →
    ∃ φ : E→E≃E, (∀ x w, φ x w=A s 0 x w) ∧
    ∃ Ψ : ℝ→E→(E×E)→(E×E),
      (∀ x z, Ψ 0 x z=z) ∧
      Measurable (fun q : Icc (0:ℝ) 1 × (E×(E×E)) => Ψ q.1 q.2.1 q.2.2) ∧
      (∀ u∈Icc (0:ℝ) 1, ∀ x, Measure.map (Ψ u x) Γ=Γ) ∧
      ∀ u∈Icc (0:ℝ) 1, ∀ x z,
        HasDerivAt (fun v => Ψ v x z)
          (δ • (jointM φ (x,(Ψ u x z).1) (Ψ u x z).2,
            f r x-f (r*Real.sqrt (1-s^2)) (x+(r*s) • A s 0 x (Ψ u x z).1))) u := by
  intro F μ f Γ hDt
  obtain ⟨P,φ,hφ,hP,Ψ,h0,hΨ,hΨC,hLaw⟩ :=
    v13_joint_scalar_skew_flow hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 δ hδ
  let K : ℝ≥0 := ⟨a,ha.le⟩
  have hK (q : ℝ) (hq : 0<q) (hqr : q≤r) : LipschitzWith K (f q) :=
    actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode q hq (hqr.trans hr1)
  let AA := fun (p : E×E) (t : ℝ) => A t 0 p.1 p.2
  have hAA (p : E×E) : AA p 0=p.2 ∧ ∀ t∈Icc 0 s, HasDerivWithinAt (AA p)
      (-r • axisForce μ F r p.1 t (AA p t)) (Icc 0 s) t := by
    refine ⟨hA₀ 0 p.1 p.2,fun t ht => ?_⟩
    have hh := hDt t ⟨by linarith [ht.1],ht.2.trans_lt hsb⟩ 0
      (show |(0:ℝ)|≤e by simpa using he.le) p.1 p.2
    simpa only [AA,axisForce,zero_pow (by decide : (2:ℕ)≠0),sub_zero] using
      hh.hasDerivWithinAt (s:=Icc 0 s)
  have hS : s∈Icc 0 s := right_mem_Icc.mpr hs.le
  have hPA (p : E×E) : P p s=AA p s := axis_paths_agree P AA f hr hs hs1 K hK hP hAA p s hS
  have hφA (x w : E) : φ x w=A s 0 x w := (hφ x w).trans (hPA (x,w))
  have hM := skew_joint_measurable Ψ
    (fun x z u hu => (hΨ u hu x z).continuousAt.continuousWithinAt)
    (fun t ht => (hΨC t ht).continuous.measurable)
  refine ⟨φ,hφA,Ψ,h0,hM,hLaw,?_⟩
  intro u hu x z
  have h := hΨ u hu x z
  change HasDerivAt (fun v => Ψ v x z)
    (δ • (jointM φ (x,(Ψ u x z).1) (Ψ u x z).2,
      f r x-axisForce μ F r x s (φ x (Ψ u x z).1))) u at h
  rw [hφA x (Ψ u x z).1] at h
  exact h

end
end ColdStartV13.FreshJointAlign

#print axioms ColdStartV13.FreshJointAlign.ordered_joint_align
