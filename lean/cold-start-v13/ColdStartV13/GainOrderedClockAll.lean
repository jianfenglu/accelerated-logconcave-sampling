import ColdStartV13.GainOrderedSpaceAll
import ColdStartV13.GainActualClockAll

/-! Exact Appendix A flow removal for every fixed physical ordered
gain/angle readout, at any finite clock-derivative order. -/

open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped Topology NNReal
namespace ColdStartV13.GainOrderedClockAll

noncomputable section
open ColdStartV13.GainActualClockAll ColdStartV13.GainOrderedSpaceAll
open ColdStartV13.GainClockJets ColdStartV13.GainClockSecond
open ColdStartV13.GainAngleRead ColdStartV13.GainSkewScalar
open ColdStartV13.GainActualForwardClock ColdStartV13.GainForwardClock
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

set_option maxHeartbeats 800000 in
/-- True finite-order derivatives at a fixed pair of gains (including
nonzero signed angles). The clock is the original autonomous
Gaussian-preserving skew flow associated to the same horizontal
terminal gain, and its integrated squared jet is independent of time.
The endpoint strength is exact; no Sobolev-size assertion is included. -/
theorem v13_ordered_all_clock_jets (n : ℕ) {U : E→ℝ} {κ a r s b e : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (hs : 0 < s) (hbs : s < b)
    (he : 0 < e) (hs1 : s < 1) (x : E) (δ : ℝ) (hδ : 0 < δ)
    (A : ℝ→ℝ→E→E→E) (hA₀ : ∀ θ x w, A 0 θ x w = w)
    (hPos : ∀ u ∈ Ioo (-b) b, ∀ θ, |θ| ≤ e → 0 < 1-u^2-θ^2)
    (hDt : ∀ u ∈ Ioo (-b) b, ∀ θ, |θ| ≤ e → ∀ y w,
      HasDerivAt (fun v => A v θ y w)
        (-r • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
          (r*Real.sqrt (1-u^2-θ^2)) (y+(r*u) • A u θ y w)) u)
    (θ t : ℝ) (hθ : |θ| ≤ e) (hθb : |θ| < b) (ht : t ∈ Icc 0 s) :
    let F := scaledPotential U a
    let μ := gibbs F
    let Γ := (stdGaussian E).prod (stdGaussian E)
    ∃ φ : E≃E, (∀ w, φ w = A s 0 x w) ∧
      let M := fun w => -((fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun b => A s 0 b w) x))
      let B := fun w => meanForce μ F r x - axisForce μ F r x s (φ w)
      let V := skewVelocity δ M B
      let Q := fun z : E×E => orderedForce A (meanForce μ F) r x z.1 z.2 t θ
      ∃ Ψ : ℝ→(E×E)→(E×E),
        (∀ p, Ψ 0 p = p) ∧
        (∀ u ∈ Icc 0 1, ∀ p, HasDerivAt (fun v => Ψ v p) (V (Ψ u p)) u) ∧
        (∀ u ∈ Icc 0 1, Measure.map (Ψ u) Γ = Γ) ∧
        ∀ u ∈ Icc 0 1,
          (∀ p, iteratedDerivWithin n (fun v => Q (Ψ v p)) (Icc 0 1) u =
            clockJet V Q n (Ψ u p)) ∧
          (∫ p, ‖iteratedDerivWithin n (fun v => Q (Ψ v p)) (Icc 0 1) u‖^2 ∂Γ) =
            ∫ p, ‖clockJet V Q n p‖^2 ∂Γ := by
  intro F μ Γ
  obtain ⟨P,φ,hφ,hP,Ψ,hΨ0,hΨ,hΨm,hV,_⟩ := v13_actual_clock_all_jets n hk ha hr hr1 hU hsc
    hLip x₀ hmode hs hs1 x δ hδ
  let K : ℝ≥0 := ⟨a,ha.le⟩
  have hK (q : ℝ) (hq : 0 < q) (hqr : q ≤ r) : LipschitzWith K (meanForce μ F q) :=
    actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode q hq (hqr.trans hr1)
  let D := fun (p : E×E) (u : ℝ) => A u 0 p.1 p.2
  have hD (p : E×E) : D p 0 = p.2 ∧ ∀ u ∈ Icc 0 s, HasDerivWithinAt (D p)
      (-r • axisForce μ F r p.1 u (D p u)) (Icc 0 s) u := by
    refine ⟨hA₀ 0 p.1 p.2,fun u hu => ?_⟩
    have h := hDt u ⟨by linarith [hu.1],hu.2.trans_lt hbs⟩ 0
      (show |(0:ℝ)| ≤ e by simpa using he.le) p.1 p.2
    simpa only [D,axisForce,zero_pow (by norm_num : (2:ℕ) ≠ 0),sub_zero] using
      h.hasDerivWithinAt (s:=Icc 0 s)
  have hPD (p : E×E) : P p s = D p s := axis_paths_agree P D (meanForce μ F) hr hs hs1 K hK hP hD
    p s (right_mem_Icc.mpr hs.le)
  have hφA (w : E) : φ w = A s 0 x w := (hφ w).trans (hPD (x,w))
  let M := fun w => -((fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun b => A s 0 b w) x))
  let B := fun w => meanForce μ F r x - axisForce μ F r x s (φ w)
  let V := skewVelocity δ M B
  have hVEq : V = skewVelocity δ
      (fun w => -((fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun b => P (b,w) s) x)))
      (fun w => meanForce μ F r x - axisForce μ F r x s (P (x,w) s)) := by
    have hM : M = (fun w => -((fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun b => P (b,w) s) x))) := by
      funext w
      unfold M
      rw [show (fun b => A s 0 b w) = (fun b => P (b,w) s) from
        funext (fun b => (hPD (b,w)).symm)]
    have hB : B = (fun w => meanForce μ F r x - axisForce μ F r x s (P (x,w) s)) := by
      funext w
      unfold B
      rw [hφ]
    unfold V
    rw [hM,hB]
  have hΨ' (u : ℝ) (hu : u ∈ Icc 0 1) (p : E×E) :
      HasDerivAt (fun v => Ψ v p) (V (Ψ u p)) u := by
    rw [hVEq]
    exact hΨ u hu p
  have hVC : ContDiff ℝ ((n-1:ℕ):WithTop ℕ∞) V := by
    rw [hVEq]
    exact hV.of_le (by exact_mod_cast Nat.sub_le n 1)
  let Q := fun z : E×E => orderedForce A (meanForce μ F) r x z.1 z.2 t θ
  have hQ : ContDiff ℝ (n:WithTop ℕ∞) Q :=
    v13_ordered_force_space_order n hk ha hr hr1 hU hsc hLip x₀ hmode hs hbs he x A hA₀ hPos hDt
      θ t hθ hθb ht
  refine ⟨φ,hφA,Ψ,hΨ0,hΨ',hΨm,fun u hu => ?_⟩
  exact ⟨fun p => clockJet_eq_iteratedDerivWithin V Q (by norm_num) Ψ hΨ' n hVC hQ p hu,
    clockJet_square_of_invariant V Q Γ (by norm_num) Ψ hΨ' hΨm n hVC hQ hu⟩

end
end ColdStartV13.GainOrderedClockAll
