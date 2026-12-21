import ColdStartV13.VisitCoefficientNativeChartData
import ColdStartV13.VisitCoefficientPhysicalMatrixPrice
/-! Exact local/initial coefficient vectors supply the scalar projections,
orthogonality, cutoff bounds and speed for the Bochner estimates. -/
namespace ColdStartV13.VisitCoefficientNativeSpeeds
open Set Finset Real MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientBlockExtraction
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.VisitCoefficientPhysicalMatrixPrice
noncomputable section
variable {p H d n : ℕ}
local notation "X" => Space d

theorem perp (β : ℝ) (a b : Fin n→ℝ) (ha : mass a<β^2) :
    (∑ i, full β a i*tangent β a b i)=0 := by
  rw [Fin.sum_univ_castSucc]
  simp only [full,tangent,Fin.lastCases_last,Fin.lastCases_castSucc]
  change dot a b+ _=0
  field_simp [(Real.sqrt_pos.mpr (sub_pos.mpr ha)).ne']
  ring

theorem local_vectors (hp : 1≤p) (ζ : Reduction p H) (j : Fin (size p H))
    {s θ β : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hθ : θ∈Icc (0:ℝ) 1) (hβ : 1/2≤β^2) :
    let a := localRetained ζ j s θ
    let b := localDirection ζ j s
    let e := full β a
    let h := tangent β a b
    let A := includeBlock (ι:=Fin d) (some true)
    let P := localP (d:=d) j
    let η := s*reduced p H ζ j
    mass e=β^2 ∧ (∑ i,e i*h i)=0 ∧ mass h≤(2*s)^2 ∧ η^2≤(2*s)^2 ∧ (θ*η)^2≤1 ∧
      P.comp (lift h)=η • A ∧ P.comp (lift e)=(θ*η) • A := by
  intro a b e h A P η
  obtain ⟨hm,hq,_⟩ := local_path hp ζ j hs hθ hβ
  have hs2 : s^2≤(1/16:ℝ)^2 := pow_le_pow_left₀ hs.1 hs.2 2
  have hsmall : mass a < β^2 := (local_mass hp ζ j s θ hθ).trans_lt (by linarith)
  have heta : η^2≤s^2 := by
    have hd := direction_mass hp ζ j s
    have hh : (localDirection ζ j s (active j))^2≤mass b := single_le_sum (s:=univ) (f:=fun i=>(b i)^2) (fun _ _=>sq_nonneg _) (mem_univ _)
    simpa [η,localDirection,retained,active_read] using hh.trans hd
  have hθ2 := pow_le_one₀ hθ.1 hθ.2 (n:=2)
  refine ⟨hm,perp β a b hsmall,hq.trans (by nlinarith [sq_nonneg s]),heta.trans (by nlinarith [sq_nonneg s]),?_,?_,?_⟩
  · rw [mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg _) hθ2).trans (heta.trans (by linarith))
  · ext1 v;exact (local_actual ζ j β s θ v).2
  · ext1 v;exact (local_actual ζ j β s θ v).1

theorem initial_vectors (hp : 1≤p) (ζ : Reduction p H) {s β : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hβ : 1/2≤β^2) :
    let a := retained p H ζ s
    let e := full β a
    let h := tangent β a (bare p H ζ)
    let A := includeBlock (ι:=Fin d) true
    let P := initialP p H d
    mass e=β^2 ∧ (∑ i,e i*h i)=0 ∧ mass h≤(2:ℝ)^2 ∧ s^2≤1 ∧
      P.comp (lift h)=A ∧ P.comp (lift e)=s • A := by
  intro a e h A P
  obtain ⟨hm,hq,_⟩ := initial_path hp ζ hs hβ
  have hs2 : s^2≤(1/16:ℝ)^2 := pow_le_pow_left₀ hs.1 hs.2 2
  have hsmall : mass a<β^2 := (retained_mass hp ζ s).trans_lt (by linarith)
  refine ⟨hm,perp β a _ hsmall,by linarith,by linarith,?_,?_⟩
  · ext1 v;exact (initial_actual ζ β s v).2
  · ext1 v;exact (initial_actual ζ β s v).1
end
end ColdStartV13.VisitCoefficientNativeSpeeds
#print axioms ColdStartV13.VisitCoefficientNativeSpeeds.local_vectors
#print axioms ColdStartV13.VisitCoefficientNativeSpeeds.initial_vectors
