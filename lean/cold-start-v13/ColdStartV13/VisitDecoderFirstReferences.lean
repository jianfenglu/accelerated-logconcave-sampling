import ColdStartV13.VisitDecoderFirstSlice
import ColdStartV13.VisitRMS
import ColdStartV13.VisitPackedScope
import ColdStartV13.VisitCoupledDiscrepancy

/-! Exact reference dependency of the actual first-output decoder:
after the initial row only the preceding table's horizontal slice can
contribute to shifts or terminal correction. The complete auxiliary
calls at those addresses are not replaced by their horizontal slices. -/
namespace ColdStartV13.VisitDecoderFirstReferences

open MeasureTheory
open ColdStartV13.Quadrature ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitCoefficients ColdStartV13.VisitShift ColdStartV13.VisitScales
open ColdStartV13.VisitPackedScope ColdStartV13.VisitCoupledDiscrepancy
open ColdStartV13.VisitDecoderFirstSlice ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitDecoderRayReplay ColdStartV13.VisitRecursiveGaussian
open ColdStartV13.VisitAuxiliaryContraction ColdStartV13.VisitRMS
open scoped BigOperators ENNReal

noncomputable section

variable {p d : ℕ}

private theorem sum_list {E : Type*} [AddCommMonoid E] {n : ℕ} (f : Fin n → E) :
    ((List.finRange n).map f).sum = ∑ i, f i := (Fin.sum_univ_def f).symm

private theorem sum_flatMap_map {α β E : Type*} [AddCommMonoid E]
    (xs : List α) (ys : α → List β) (f : β → E) :
    ((xs.flatMap ys).map f).sum = (xs.map fun a => ((ys a).map f).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons,ih]

private theorem allCube_vector_sum (f : Cube p → Vec d) :
    ((allCube p).map f).sum = ∑ j, f j := by
  simp only [allCube,sum_flatMap_map,List.map_map,Function.comp_def,sum_list,
    Cube,Fintype.sum_prod_type]

def zeroOutput (q L : ℝ) (cfg : Config p d) (S G : Vec d) : Config p d :=
  outputCfg cfg (gridRows q L cfg S G) 0

def sliceAddress (slot : ℕ) (v : Axis p) : Addr p := (slot,Sum.inr (firstSlice p v))

private theorem zeroOutput_refs (hp : 1≤p) (q L : ℝ) (cfg : Config p d) (S G : Vec d)
    (hE : endpoint (R q (cfg.row.radius*cfg.row.speed))≠0) :
    let r := cfg.row.radius
    let R₀ := R q (r*cfg.row.speed)
    (zeroOutput q L cfg S G).row.refs =
      (cfg.row.refs.map fun aw => (aw.1,0)) ++
        ((allCube p).map fun j => ((cfg.scope.length,Sum.inr j),
          coefficient p r cfg.row.speed R₀ L (outIndex 0) j)) := by
  intro r R₀
  change (cfg.row.refs.map fun aw => (aw.1,(1-tAt p R₀ (outIndex 0)/endpoint R₀)*aw.2)) ++
    ((allCube p).map fun j => ((cfg.scope.length,Sum.inr j),
      coefficient p r cfg.row.speed R₀ L (outIndex 0) j)) = _
  rw [(out_coords hp 0 R₀ L).1,div_self hE]
  simp

/-- Exact active reference membership, not merely a superset: no retained
old reference survives a decoder output, and each nonzero horizontal
coefficient refers to a stored node of the immediately preceding cube. -/
theorem zeroOutput_active_iff (hp : 1≤p) (q L : ℝ) (cfg : Config p d) (S G : Vec d)
    (hE : endpoint (R q (cfg.row.radius*cfg.row.speed))≠0) (aw : Addr p × ℝ) :
    let r := cfg.row.radius
    let R₀ := R q (r*cfg.row.speed)
    aw ∈ activeRefs (zeroOutput q L cfg S G).row ↔
      ∃ v : Axis p, aw=(sliceAddress cfg.scope.length v,horizontalRow p r R₀ (Fin.last _) v) ∧ aw.2≠0 := by
  intro r R₀
  simp only [activeRefs,List.mem_filter,decide_eq_true_eq]
  rw [zeroOutput_refs hp q L cfg S G hE,List.mem_append]
  constructor
  · rintro ⟨hm,hne⟩
    rcases hm with hm|hm
    · obtain ⟨w,_,he⟩ := List.mem_map.mp hm
      exact (hne ((congrArg Prod.snd he).symm)).elim
    · obtain ⟨v,_,he⟩ := List.mem_map.mp hm
      have hn : coefficient p r cfg.row.speed R₀ L (outIndex 0) v ≠ 0 :=
        fun h => hne ((congrArg Prod.snd he).symm.trans h)
      rw [← firstSlice_endpoint p,firstSlice_coefficient hp] at hn he
      have hs : v.1=0 ∧ v.2.2=middle p := by
        by_contra h
        exact hn (ite_eq_right h)
      rw [ite_eq_left hs] at he
      have hv : v=firstSlice p v.2.1 := Prod.ext hs.1 (Prod.ext rfl hs.2)
      have he' : ((cfg.scope.length,Sum.inr v),horizontalRow p r R₀ (Fin.last _) v.2.1) =
        (sliceAddress cfg.scope.length v.2.1,horizontalRow p r R₀ (Fin.last _) v.2.1) := by
        exact congrArg (fun w => ((cfg.scope.length,Sum.inr w),horizontalRow p r R₀ (Fin.last _) v.2.1)) hv
      exact ⟨v.2.1,he.symm.trans he',hne⟩
  · rintro ⟨v,he,hne⟩
    refine ⟨Or.inr (List.mem_map.mpr ⟨firstSlice p v,allCube_mem _,?_⟩),hne⟩
    rw [he,← firstSlice_endpoint p,firstSlice_coefficient hp]
    simp [firstSlice,sliceAddress,r,R₀]

/-- All old rows vanish even in the all-column formal correction. The
surviving linear combination is a 1D expression on the genuine scope. -/
theorem zeroOutput_correction (hp : 1≤p) (q L : ℝ) (cfg : Config p d) (S G : Vec d)
    (hE : endpoint (R q (cfg.row.radius*cfg.row.speed))≠0) (C : Addr p → Vec d) :
    let r := cfg.row.radius
    let R₀ := R q (r*cfg.row.speed)
    correction (zeroOutput q L cfg S G).row C =
      ∑ v, horizontalRow p r R₀ (Fin.last _) v • C (sliceAddress cfg.scope.length v) := by
  intro r R₀
  unfold correction
  rw [zeroOutput_refs hp q L cfg S G hE,List.map_append,List.sum_append]
  simp only [List.map_map,Function.comp_def,zero_smul,List.map_const',List.sum_replicate,nsmul_zero,zero_add]
  rw [allCube_vector_sum,← firstSlice_endpoint p,firstSlice_feedback hp]
  rfl

/-- On the raw decoder's shared tape, the next shift discrepancy needs
only actual-vs-signed returns at these addresses. This remains true
when the signed return is zero at the last radius, and does not claim
that the raw visits skip their terminal gradient calls. -/
theorem zeroOutput_shift_error (hp : 1≤p) (q L : ℝ) (cfg : Config p d) (S G : Vec d)
    (hE : endpoint (R q (cfg.row.radius*cfg.row.speed))≠0)
    (noise : Noise p d) (k : ℕ) (actual ideal : Addr p → Vec d) :
    let r := cfg.row.radius
    let R₀ := R q (r*cfg.row.speed)
    let next := zeroOutput q L cfg S G
    shiftWith q noise k next actual-shiftWith q noise k next ideal =
      ∑ v, horizontalRow p r R₀ (Fin.last _) v •
        (actual (sliceAddress cfg.scope.length v)-ideal (sliceAddress cfg.scope.length v)) := by
  intro r R₀ next
  rw [coupled_shift_sub]
  exact zeroOutput_correction hp q L cfg S G hE _

/-- This is the direct row required on the off-ray auxiliary outputs.
Its copied endpoint angle is zero at all clock nodes, but the angular
derivative prefix survives at a positive upper time. Thus setting
the output angle to zero does not remove the derivative read. -/
theorem auxiliary_output_coefficient {p : ℕ} (hp : 1≤p) (r δ R L : ℝ) (i : Clock p) :
    let u := node ((2^p)^2) i
    coefficient p r δ R L (outIndex i) =
      (r*endpoint R) • (-(r • dRow p R 0 1 (1/2))-(δ/(R^2/L)) • zdRow p R u) := by
  intro u
  obtain ⟨ht,hθ⟩ := out_coords hp i R L
  have hv : node (2^p) (outIndex i).2.1=1 := last_node p
  have hz : node (2^p) (outIndex i).2.2=1/2 := mid_node hp
  unfold coefficient
  dsimp only
  rw [ht,hθ,mul_zero,zero_smul,add_zero,hv,hz]
  congr 1
  unfold thetaW
  congr 1
  change r • (dRow p R u 1 (1/2)-dRow p R 0 1 (1/2)-dRow p R u 1 (1/2)) = _
  rw [show dRow p R u 1 (1/2)-dRow p R 0 1 (1/2)-dRow p R u 1 (1/2) =
    -dRow p R 0 1 (1/2) by abel,smul_neg]

section ScopedRMS
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Actual next raw shift against its signed same-tape counterpart.
The only required L² returns are on the immediately preceding slice.
The shape data are deterministic; centers and queried returns are
allowed to depend on the entire underlying history. -/
theorem zeroOutput_actual_shift_rms (hp : 1≤p) (q L : ℝ) (k : ℕ) (μ : Measure Ω)
    (grad : Vec d→Vec d) (cfg : Ω→Config p d) (S G : Ω→Vec d)
    (noise : Ω→Noise p d) (ideal : Ω→Addr p→Vec d)
    (shape : Config p d)
    (hRadius : ∀ ω, (cfg ω).row.radius=shape.row.radius)
    (hSpeed : ∀ ω, (cfg ω).row.speed=shape.row.speed)
    (hSlot : ∀ ω, (cfg ω).scope.length=shape.scope.length)
    (hE : endpoint (R q (shape.row.radius*shape.row.speed))≠0) :
    let B := horizontalRow p shape.row.radius (R q (shape.row.radius*shape.row.speed)) (Fin.last _)
    let N := fun ω => zeroOutput q L (cfg ω) (S ω) (G ω)
    let actual := fun ω => refValue q L grad (noise ω) k (N ω)
    let e := fun (v : Axis p) (ω : Ω) =>
      WithLp.toLp 2 (actual ω (sliceAddress shape.scope.length v) -
        ideal ω (sliceAddress shape.scope.length v))
    let Δ := fun ω =>
      WithLp.toLp 2 (shiftWith q (noise ω) k (N ω) (actual ω) -
        shiftWith q (noise ω) k (N ω) (ideal ω))
    (∀ v, MemLp (e v : Ω→Space d) 2 μ) →
    MemLp (Δ : Ω→Space d) 2 μ ∧ rms μ Δ ≤ ∑ v, |B v| * rms μ (e v) := by
  intro B N actual e Δ hFit
  have he : (Δ : Ω→Space d) = fun ω => ∑ v, B v • e v ω := by
    funext ω
    have hE' : endpoint (R q ((cfg ω).row.radius*(cfg ω).row.speed))≠0 := by
      rwa [hRadius ω,hSpeed ω]
    have h := zeroOutput_shift_error hp q L (cfg ω) (S ω) (G ω) hE'
      (noise ω) k (actual ω) (ideal ω)
    dsimp only at h
    rw [hRadius ω,hSpeed ω,hSlot ω] at h
    change WithLp.toLp 2 (shiftWith q (noise ω) k (N ω) (actual ω) -
      shiftWith q (noise ω) k (N ω) (ideal ω)) = _
    rw [h,WithLp.toLp_sum]
    exact Finset.sum_congr rfl fun v _ => WithLp.toLp_smul ..
  rw [he]
  exact rms_weighted_sum_le μ B e hFit

end ScopedRMS

variable {A K s m : ℕ}

/-- Literal decoder ray geometry, so signed comparison and actual
center-erased branch have identical address support. -/
theorem rayGeometry_active_iff (P : Setup A K s d m) {j : ℕ} (hj : j<m)
    (aw : Addr (s*A) × ℝ) :
    let c := geometry A K s d j
    let r := c.row.radius
    let R₀ := R (Precision.q A K) (r*c.row.speed)
    aw ∈ activeRefs (geometry A K s d (j+1)).row ↔
      ∃ v : Axis (s*A), aw=(sliceAddress c.scope.length v,
        horizontalRow (s*A) r R₀ (Fin.last _) v) ∧ aw.2≠0 := by
  intro c r R₀
  have hp : 1≤s*A := Nat.mul_pos (by
    have h := Precision.exponent_ge_four P.grid P.dyadic
    omega) (by have h := P.large; omega)
  have hR := (live_geometry (geometry_live P hj.le) P.large P.grid P.dyadic P.cutoff).2.2.2.2.2.2.1
  have hRp := (live_geometry (geometry_live P hj.le) P.large P.grid P.dyadic P.cutoff).2.2.2.2.1
  change R₀≤1/2 at hR
  change 0<R₀ at hRp
  have hE : endpoint R₀≠0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
  exact zeroOutput_active_iff hp (Precision.q A K) (Precision.bits A K s) c 0 0 hE aw

end
end ColdStartV13.VisitDecoderFirstReferences

#print axioms ColdStartV13.VisitDecoderFirstReferences.zeroOutput_active_iff
#print axioms ColdStartV13.VisitDecoderFirstReferences.zeroOutput_shift_error
#print axioms ColdStartV13.VisitDecoderFirstReferences.auxiliary_output_coefficient
#print axioms ColdStartV13.VisitDecoderFirstReferences.zeroOutput_actual_shift_rms
#print axioms ColdStartV13.VisitDecoderFirstReferences.rayGeometry_active_iff
