import ColdStartV13.VisitStackAmbientCount
import ColdStartV13.SmoothGibbsCurvature
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace ColdStartV13.VisitStackAmbientCurvature
open Set MeasureTheory Finset
open ColdStartV13.GibbsCurvature ColdStartV13.SmoothGibbsCurvature
open ColdStartV13.VisitStackAmbientCount ColdStartV13.Precision
open ColdStartV13.VisitGrid
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GaussianConvolution
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)

structure Point (d : ℕ) where
  radius : ℝ
  atPosition : V (Fin d)
  pos : 0<radius
  upper : radius≤1

def energy (U : E→ℝ) (a : ℝ) (P : Point d) (v : E) : ℝ :=
  fderiv ℝ (fderiv ℝ (smoothedPotential (gibbs (scaledPotential U a)) P.radius)) P.atPosition v v

theorem point_energy {U : E→ℝ} {κ a : ℝ} (hk : 1≤κ) (ha : 0<a)
    (hsc : StrongConvexOn univ κ⁻¹ U) (hd : Differentiable ℝ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : E) (hmode : ∀ x,U x₀≤U x) (P : Point d) (v : E) :
    0≤energy U a P v ∧ energy U a P v≤a*‖v‖^2 := by
  have h := (v13_normalized_posterior_curvature hk ha P.pos P.upper hsc hd hLip x₀ hmode).2.1
    P.atPosition v
  have hk' : 0<κ := by linarith
  exact ⟨(show 0≤a/(κ+a)*‖v‖^2 by positivity).trans h.1,h.2⟩

/-- Exact table layout for the native ambient normalizer, including
the current flow integral and t²-weighted continuous initial row.
The point parametrizations remain arbitrary, so the chosen centers
can be the original physical ones without any extra distribution law. -/
structure Tape (d p m : ℕ) where
  rootRow : Clock p→Point d
  endpoint : Point d
  initialAt : Point d
  t : ℝ
  tWeight : t^2≤1
  localRow : Fin m→Cube p→Point d
  localInput : Fin m→Point d
  localOutput : Fin m→Point d
  flow : Fin m→ℝ→Point d
  duration : Fin m→ℝ
  duration_nonneg : ∀ i,0≤duration i
  duration_le_one : ∀ i,duration i≤1

def tableEnergy {p m : ℕ} (U : E→ℝ) (a : ℝ) (T : Tape d p m) (v : E) : ℝ :=
  (∑ j,energy U a (T.rootRow j) v)+energy U a T.endpoint v+T.t^2*energy U a T.initialAt v+
  ∑ i,((∑ j,energy U a (T.localRow i j) v)+energy U a (T.localInput i) v+
    energy U a (T.localOutput i) v+∫ b in 0..T.duration i,energy U a (T.flow i b) v)

theorem table_ambient {A K s m : ℕ} (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s)
    (hCut : A^2≤K) (hm : m≤K) {U : E→ℝ} {κ a : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hsc : StrongConvexOn univ κ⁻¹ U) (hd : Differentiable ℝ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : E) (hmode : ∀ x,U x₀≤U x) (T : Tape d (s*A) m) (v : E)
    (hf : ∀ i,IntervalIntegrable (fun b=>energy U a (T.flow i b) v)
      volume 0 (T.duration i)) :
    tableEnergy U a T v≤(21*(q A K)⁻¹^2)*a*‖v‖^2 := by
  let B := a*‖v‖^2
  have hB : 0≤B := by dsimp [B]; positivity
  have hp (P : Point d) := (point_energy hk ha hsc hd hLip x₀ hmode P v).2
  have hsum {J : Type} [Fintype J] (P : J→Point d) :
      (∑ j,energy U a (P j) v)≤(Fintype.card J:ℝ)*B := by
    calc
      _ ≤ ∑ _j : J,B := sum_le_sum fun j _=>hp (P j)
      _ = _ := by simp
  have hInit : T.t^2*energy U a T.initialAt v≤B := by
    have h := mul_le_mul (T.tWeight) (hp T.initialAt)
      (point_energy hk ha hsc hd hLip x₀ hmode T.initialAt v).1 (by norm_num)
    simpa only [one_mul] using h
  have hflow (i : Fin m) : (∫ b in 0..T.duration i,energy U a (T.flow i b) v)≤B := by
    calc
      _ ≤ ∫ _b in 0..T.duration i,B := intervalIntegral.integral_mono_on
        (T.duration_nonneg i) (hf i) (intervalIntegrable_const) (fun b _=>hp (T.flow i b))
      _ = T.duration i * B := by simp
      _ ≤ _ := mul_le_of_le_one_left hB (T.duration_le_one i)
  have hl (i : Fin m) :
      ((∑ j,energy U a (T.localRow i j) v)+energy U a (T.localInput i) v+
      energy U a (T.localOutput i) v+∫ b in 0..T.duration i,energy U a (T.flow i b) v)
      ≤((Fintype.card (Cube (s*A)):ℝ)+3)*B := by
    have hh := add_le_add (add_le_add (add_le_add (hsum (T.localRow i)) (hp (T.localInput i)))
      (hp (T.localOutput i))) (hflow i)
    exact hh.trans_eq (by ring)
  have hL :
      (∑ i,((∑ j,energy U a (T.localRow i j) v)+energy U a (T.localInput i) v+
      energy U a (T.localOutput i) v+∫ b in 0..T.duration i,energy U a (T.flow i b) v))
      ≤ (m:ℝ)*(((Fintype.card (Cube (s*A)):ℝ)+3)*B) := by
    calc
      _ ≤ ∑ _i : Fin m,(((Fintype.card (Cube (s*A)):ℝ)+3)*B) :=
        sum_le_sum fun i _=>hl i
      _ = _ := by simp
  unfold tableEnergy
  have hTotal := add_le_add (add_le_add (add_le_add (hsum T.rootRow) (hp T.endpoint)) hInit) hL
  exact (hTotal.trans_eq (show _=(((Fintype.card (Clock (s*A)):ℝ)+2+(m:ℝ)*((Fintype.card (Cube (s*A)):ℝ)+3))*B) by ring)).trans
    ((mul_le_mul_of_nonneg_right (comparison_tape_count hA hK hdy hCut hm) hB).trans_eq (by dsimp [B]; ring))

#print axioms table_ambient
end
end ColdStartV13.VisitStackAmbientCurvature
