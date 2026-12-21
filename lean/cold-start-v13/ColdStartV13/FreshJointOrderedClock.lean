import ColdStartV13.GainJointSkewFlow
import ColdStartV13.FreshJointMeasure
import ColdStartV13.GainForwardClock
import ColdStartV13.GainSkewRead

/-! A single measurable original skew clock compatible with one fixed
ordered gain family, simultaneously for every external center. -/
namespace ColdStartV13.FreshJointOrderedClock
open Set MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.GainJointSkewFlow ColdStartV13.GainForwardClock ColdStartV13.FreshJointMeasure
open ColdStartV13.GainAngleFlow ColdStartV13.GainAngleRead ColdStartV13.GainSkewRead
open ColdStartV13.GainSkewScalar ColdStartV13.GainSkewRegularity ColdStartV13.GainTriangularC1
open ColdStartV13.GainActualForwardClock ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open scoped NNReal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

set_option maxHeartbeats 850000 in
/-- The actual Gaussian-preserving skew from the joint frozen-center
flow gives the two original clocks for the very same ordered family.
No choice of an orbit separately for each conditioning value. -/
theorem joint_ordered_skew {U : E→ℝ} {κ a r s b e : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀≤U x) (hs : 0<s) (hs1 : s<1)
    (hsb : s<b) (he : 0<e) (δ : ℝ) (hδ : 0<δ)
    (A : ℝ→ℝ→E→E→E)
    (hAC : ContDiffOn ℝ 1 (fun p : AngleState E => A p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Ioo (-b) b ×ˢ (univ : Set (ℝ×(E×E)))))
    (hA₀ : ∀ θ x w, A 0 θ x w=w)
    (hEven : ∀ t∈Icc 0 s, ∀ θ x w, A t (-θ) x w=A t θ x w)
    (hPos : ∀ t∈Ioo (-b) b, ∀ θ, |θ|≤e → 0<1-t^2-θ^2) :
    let F := scaledPotential U a
    let μ := gibbs F
    let f := meanForce μ F
    let Γ := (stdGaussian E).prod (stdGaussian E)
    (∀ t∈Ioo (-b) b, ∀ θ, |θ|≤e → ∀ x w,
      HasDerivAt (fun y => A y θ x w)
        (-r • f (r*Real.sqrt (1-t^2-θ^2)) (x+(r*t) • A t θ x w)) t) →
    ∃ Ψ : ℝ→E→(E×E)→(E×E),
      (∀ x z, Ψ 0 x z=z) ∧
      Measurable (fun q : Icc (0:ℝ) 1 × (E×(E×E)) => Ψ q.1 q.2.1 q.2.2) ∧
      (∀ u∈Icc (0:ℝ) 1, ∀ x, Measure.map (Ψ u x) Γ=Γ) ∧
      (∀ x z, ContinuousOn (fun u => (Ψ u x z).1) (Icc (0:ℝ) 1)) ∧
      ∀ x z, let W := fun u => (Ψ u x z).1
             let G := fun u => (Ψ u x z).2
             let C := fun u => A s 0 x (W u)
             (∀ u∈Icc (0:ℝ) 1, HasDerivAt G
                (δ • (f r x-f (r*Real.sqrt (1-s^2)) (x+(r*s) • C u))) u) ∧
             ∀ u∈Icc (0:ℝ) 1,
                C u=C 0+δ •
                  (∫ v in (0:ℝ)..u, deriv (angleImpulse A f r s x (W v) (G v)) 0) := by
  intro F μ f Γ hDt
  obtain ⟨P,φ,hφ,hP,Ψ,h0,hΨ,hΨC,hLaw⟩ :=
    v13_joint_scalar_skew_flow hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 δ hδ
  obtain ⟨B,hB,hBC,_,hBInv⟩ :=
    v13_scalar_skew_is_c1 hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1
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
  have hPB (p : E×E) : P p s=B p s := axis_paths_agree P B f hr hs hs1 K hK hP hB p s hS
  have hPA (p : E×E) : P p s=AA p s := axis_paths_agree P AA f hr hs hs1 K hK hP hAA p s hS
  have hφA (x w : E) : φ x w=A s 0 x w := (hφ x w).trans (hPA (x,w))
  have hφC : ContDiff ℝ 2 (fun p : E×E => φ p.1 p.2) := by
    have hEq : (fun p : E×E => φ p.1 p.2) = fun p => B p s :=
      funext fun p => (hφ p.1 p.2).trans (hPB p)
    rw [hEq]
    exact hBC s hS
  have hφI (x : E) : ContDiff ℝ 2 (φ x).symm := by
    obtain ⟨g,hg,_,hgI,_⟩ := hBInv s hS x
    have hEq : φ x=g := Equiv.ext fun w => ((hφ x w).trans (hPB (x,w))).trans (hg w).symm
    rwa [hEq]
  have hφC' (x : E) : ContDiff ℝ 1 (φ x) := by
    exact (hφC.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num)
  have hWCG (x : E) (z : E×E) : ContinuousOn (fun u => Ψ u x z) (Icc (0:ℝ) 1) :=
    fun u hu => (hΨ u hu x z).continuousAt.continuousWithinAt
  have hM : Measurable (fun q : Icc (0:ℝ) 1 × (E×(E×E)) => Ψ q.1 q.2.1 q.2.2) := by
    exact skew_joint_measurable Ψ hWCG (fun t ht => (hΨC t ht).continuous.measurable)
  refine ⟨Ψ,h0,hM,hLaw,fun x z => continuous_fst.comp_continuousOn (hWCG x z),?_⟩
  intro x z W G C
  have hf : ContDiffOn ℝ 1 (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ : Set E)) :=
    actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode 1
  have hD (v : ℝ) : HasDerivAt (angleImpulse A f r s x (W v) (G v))
      (-(fderiv ℝ (fun y => A s 0 y (W v)) x) (G v)) 0 :=
    angleImpulse_hasDerivAt A f hr hs hsb he hf hAC hA₀ hEven hPos hDt x (W v) (G v)
  have hDW (u : ℝ) (hu : u∈Icc (0:ℝ) 1) :
      HasDerivAt W (δ • ((-((fderiv ℝ (φ x).symm (φ x (W u))).comp
        (fderiv ℝ (fun y => A s 0 y (W u)) x))) (G u))) u := by
    have h := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt u (hΨ u hu x z)
    have hfun : (fun y => φ y (W u)) = fun y => A s 0 y (W u) :=
      funext fun y => hφA y (W u)
    have hm := jointM_eq_scalar φ hφC (fun y => (hφI y).differentiable (by norm_num)) x (W u)
    rw [hfun] at hm
    change HasDerivAt W (δ • jointM φ (x,W u) (G u)) u at h
    rw [hm] at h
    exact h
  have hDC (u : ℝ) (hu : u∈Icc (0:ℝ) 1) :
      HasDerivAt C (δ • deriv (angleImpulse A f r s x (W u) (G u)) 0) u := by
    have h := skew_endpoint_read_derivative (fun p : E×E => A s 0 p.1 p.2) x (φ x)
      (hφC' x) ((hφI x).of_le (by norm_num)) (hφA x) δ W G (hDW u hu)
    rw [(hD u).deriv]
    simpa only [C,smul_neg,neg_smul] using h
  constructor
  · intro u hu
    have h := (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt u (hΨ u hu x z)
    change HasDerivAt G (δ • (f r x-axisForce μ F r x s (φ x (W u)))) u at h
    rw [hφA x (W u)] at h
    exact h
  · intro u hu
    let D := fun z : E => fderiv ℝ (fun y => A s 0 y z) x
    have hCG : ContDiff ℝ 1 (fun p : E×E => A s 0 p.1 p.2) := by
      have eq : (fun p : E×E => A s 0 p.1 p.2) = fun p => φ p.1 p.2 :=
        funext fun p => (hφA p.1 p.2).symm
      rw [eq]
      exact hφC.of_le (by norm_num)
    have hDCon : Continuous D := by
      have heq (w : E) : D w = (fderiv ℝ (fun p : E×E => A s 0 p.1 p.2) (x,w)).comp
          (ContinuousLinearMap.inl ℝ E E) := by
        have hd := (hCG.differentiable one_ne_zero (x,w)).hasFDerivAt
        have hc := hd.comp x (hasFDerivAt_prodMk_left (𝕜:=ℝ) x w)
        exact hc.fderiv
      rw [show D = fun z => (fderiv ℝ (fun p : E×E => A s 0 p.1 p.2) (x,z)).comp
        (ContinuousLinearMap.inl ℝ E E) from funext heq]
      exact ((contDiff_one_iff_fderiv.mp hCG).2.comp (continuous_const.prodMk continuous_id)).clm_comp
        continuous_const
    have hS' : Icc 0 u ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right hu.2
    have hIntegrable : IntervalIntegrable
        (fun v => deriv (angleImpulse A f r s x (W v) (G v)) 0) volume 0 u := by
      have hSlope (v : ℝ) : deriv (angleImpulse A f r s x (W v) (G v)) 0 =
          -(D (W v)) (G v) := (hD v).deriv
      simp_rw [hSlope]
      have hcon : ContinuousOn (fun v => -(D (W v)) (G v)) (Icc 0 u) :=
        (((hDCon.comp_continuousOn (continuous_fst.comp_continuousOn (hWCG x z))).clm_apply
          (continuous_snd.comp_continuousOn (hWCG x z))).neg).mono hS'
      exact hcon.intervalIntegrable_of_Icc hu.1
    have hC : ContinuousOn C (Icc 0 u) :=
      fun v hv => (hDC v (hS' hv)).continuousAt.continuousWithinAt
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1 hC
      (fun v hv => hDC v (hS' (Ioo_subset_Icc_self hv))) (hIntegrable.smul δ)
    rw [intervalIntegral.integral_smul] at h
    exact eq_add_of_sub_eq' h.symm

end
end ColdStartV13.FreshJointOrderedClock

#print axioms ColdStartV13.FreshJointOrderedClock.joint_ordered_skew
