import ColdStartV13.FreshCreatorSignedRow
import ColdStartV13.FreshIdealOrderedRow

/-! The actual source cube is evaluated with the creator's retained
center, standardized signed shift, and fresh gain, on the same tape. -/
namespace ColdStartV13.FreshCreatorTrueRead

open Set MeasureTheory
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitScales
open ColdStartV13.VisitCreatorRMS ColdStartV13.VisitArrayConditioning
open ColdStartV13.GainAngleFlow ColdStartV13.GainAngleRead
open ColdStartV13.FreshIdealRow ColdStartV13.FreshCubeResidual ColdStartV13.Quadrature
open ColdStartV13.QuadratureError
noncomputable section

variable {Ω : Type*} {p d n : ℕ} {q L : ℝ}

set_option maxHeartbeats 600000 in
/-- The one-node actual ideal-row premise of the L² fit. All tape
values are those of the given source Creator at this realization;
the witness inputs are the genuine ordered ODE and two skew
identities on those initial values. -/
theorem creator_exact_ideal_node (D : Creator (Ω:=Ω) p d q L n) (ω : Ω) (i : Cube p)
    (hr : 0<D.radius) {s e b : ℝ}
    (A : ℝ→ℝ→Space d→Space d→Space d) (f : ℝ→Space d→Space d)
    (W G : ℝ→Space d) (hW : ContinuousOn W (Icc (0:ℝ) 1))
    (hA : ContDiffOn ℝ 1 (fun z : AngleState (Space d) => A z.1 z.2.1 z.2.2.1 z.2.2.2)
      (Ioo (-b) b ×ˢ (univ : Set (ℝ×(Space d×Space d)))))
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ : Set (Space d))))
    (hA₀ : ∀ θ x w, A 0 θ x w=w)
    (hDt : ∀ t∈Ioo (-b) b, ∀ θ, |θ|≤e → ∀ x w,
      HasDerivAt (fun y => A y θ x w)
        (-D.radius • f (D.radius*Real.sqrt (1-t^2-θ^2)) (x+(D.radius*t) • A t θ x w)) t) :
    let ρ := R q (D.radius*D.speed)
    let x := WithLp.toLp 2 (D.x ω)
    let w := WithLp.toLp 2
      (shiftStandardization q (D.noise ω) n (D.cfg ω) (D.idealRef ω) (D.Q ω))
    let g := WithLp.toLp 2 (readGain (D.noise ω) (D.cfg ω))
    let u := node ((2^p)^2) i.1
    let v := node (2^p) i.2.1
    let z := node (2^p) i.2.2
    let t := tAt p ρ i
    let θ := θAt p ρ L i
    let C := fun j => A s 0 x (W j)
    let Q := fun j t θ => orderedForce A f D.radius x (W j) (G j) t θ
    let F := fun j k y => Q j (time p ρ k) (tilt ρ L y)
    let Fz := fun j k y => deriv (F j k) y
    let Y := shiftedCenter A D.radius x (G u) θ+(D.radius*t) • orderedRead A D.radius x (W u) (G u) t θ
    0<ρ → ρ≤1/2 → s=ColdStartV13.VisitShift.endpoint ρ → s<b →
    0<e → e<b → s^2+e^2<1 → 0<ρ^2/L →
    (∀ y∈Icc (0:ℝ) 1, |tilt ρ L y|≤e) →
    W 0=w → G 0=g →
    C u=C 0+D.speed • (∫ j in (0:ℝ)..u, deriv (fun α => ∫ t in (0:ℝ)..s, Q j t α) 0) →
    (∀ j∈Icc (0:ℝ) 1, HasDerivAt G
      (D.speed • (f D.radius x-f (D.radius*ρ) (x+(D.radius*s) • C j))) j) →
    Y=centerFromPrim D.radius t θ D.speed (ρ^2/L) x w g (primitives p ρ F Fz u v z) ∧
      f (D.radius*scale p ρ L i) Y=F u v z := by
  intro ρ x w g u v z t θ C Q F Fz Y hR hR1 hS hsb he heb hDisk hψ hTilt hw hg hClock hG
  have hu : u∈Icc (0:ℝ) 1 := node_mem_unitInterval ((2^p)^2) i.1
  have hv : v∈Icc (0:ℝ) 1 := node_mem_unitInterval (2^p) i.2.1
  have hz : z∈Icc (0:ℝ) 1 := node_mem_unitInterval (2^p) i.2.2
  obtain ⟨h,hn⟩ := ordered_signed_row (p:=p) hr hR hR1 hS hsb he heb hDisk hψ
    hTilt A f hA hf hA₀ hDt x W G hW hu hv hz hClock hG
  change Y=centerFromPrim D.radius t θ D.speed (ρ^2/L) x (W 0) (G 0)
    (primitives p ρ F Fz u v z) at h
  exact ⟨by rwa [← hw,← hg],hn⟩

end
end ColdStartV13.FreshCreatorTrueRead

#print axioms ColdStartV13.FreshCreatorTrueRead.creator_exact_ideal_node
