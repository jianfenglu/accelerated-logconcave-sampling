import ColdStartV13.VisitScheduledDriver
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Product-Gaussian realization of the scalar draw source

Every elementary draw of the scheduled moderate driver is an evaluation
at a typed address. Initialization, length, physical projections,
physical/decoder visits, refresh, and final smoothing have disjoint tags.
The law of every injectively selected family (in particular every
finite cylinder of distinct requests) is exactly the IID scalar normal
product. Repeated evaluations of an address do not create new draws;
no-collision of the actual visit labels is a distinct question.
-/

namespace ColdStartV13.VisitGaussianSupply

open MeasureTheory ProbabilityTheory VisitScheduledDriver VisitController

noncomputable section

inductive VectorTag (p : ℕ)
  | firstX | firstP
  | physicalBase (time slot : ℕ)
  | physicalVisit (time : ℕ) (path : List (Edge p)) (role : NoiseRole)
  | position (time : ℕ) | refresh (time : ℕ)
  | decoderRoot
  | decoderBase (slot : ℕ)
  | decoderVisit (path : List (Edge p)) (role : NoiseRole)
  | decoderSmooth

abbrev VectorAddress := Σ p : ℕ, VectorTag p
abbrev Address (d : ℕ) := (ℕ × Fin 2) ⊕ (VectorAddress × Fin d)
abbrev Realization (d : ℕ) := Address d → ℝ

def baseMeasure (d : ℕ) : Measure (Realization d) :=
  Measure.infinitePi (fun _ : Address d => gaussianReal 0 1)

instance baseMeasure_prob (d : ℕ) : IsProbabilityMeasure (baseMeasure d) := by
  unfold baseMeasure
  infer_instance

def readScalar {d : ℕ} (ω : Realization d) (t : ℕ) (which : Fin 2) : ℝ :=
  ω (.inl (t,which))

def readVector {d p : ℕ} (ω : Realization d) (tag : VectorTag p) : Vec d :=
  fun i => ω (.inr (⟨p,tag⟩,i))

def source {d : ℕ} (ω : Realization d) : Supply d where
  firstX := readVector ω (VectorTag.firstX (p:=0))
  firstP := readVector ω (VectorTag.firstP (p:=0))
  step p t := {
    g₁ := readScalar ω t 0
    g₂ := readScalar ω t 1
    base := fun j => readVector ω (VectorTag.physicalBase (p:=p) t j)
    fresh := fun path role => readVector ω (.physicalVisit t path role)
    position := readVector ω (VectorTag.position (p:=p) t)
    refresh := readVector ω (VectorTag.refresh (p:=p) t)
  }
  finish p := {
    root := readVector ω (VectorTag.decoderRoot (p:=p))
    base := fun j => readVector ω (VectorTag.decoderBase (p:=p) j)
    fresh := fun path role => readVector ω (.decoderVisit path role)
    smooth := readVector ω (VectorTag.decoderSmooth (p:=p))
  }

theorem coordinates_independent (d : ℕ) :
    iIndepFun (fun (a : Address d) (ω : Realization d) => ω a) (baseMeasure d) := by
  exact iIndepFun_infinitePi (X:=fun _ (r : ℝ) => r) (fun _ => measurable_id)

theorem coordinate_standard {d : ℕ} (a : Address d) :
    HasLaw (fun ω : Realization d => ω a) (gaussianReal 0 1) (baseMeasure d) :=
  ⟨(measurable_pi_apply a).aemeasurable, Measure.infinitePi_map_eval _ _⟩

theorem indexed_cylinder_gaussian {d : ℕ} {I : Type*} [Fintype I]
    (whereAt : I → Address d) (hi : Function.Injective whereAt) :
    HasLaw (fun (ω : Realization d) (i : I) => ω (whereAt i))
      (Measure.pi (fun _ : I => gaussianReal 0 1)) (baseMeasure d) := by
  refine ⟨(measurable_pi_iff.mpr fun i => measurable_pi_apply (whereAt i)).aemeasurable, ?_⟩
  unfold baseMeasure
  rw [Measure.map_infinitePi_infinitePi_of_inj hi, Measure.infinitePi_eq_pi]

theorem vector_standard {d p : ℕ} (tag : VectorTag p) :
    HasLaw (fun ω : Realization d => readVector ω tag)
      (Measure.pi (fun _ : Fin d => gaussianReal 0 1)) (baseMeasure d) :=
  indexed_cylinder_gaussian (fun i => .inr (⟨p,tag⟩,i)) (by
    intro i j h
    exact congrArg Prod.snd (Sum.inr.inj h))

theorem vector_standard_withLp {d p : ℕ} (tag : VectorTag p) :
    HasLaw (fun ω : Realization d => WithLp.toLp 2 (readVector ω tag) : Realization d → EuclideanSpace ℝ (Fin d))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) (baseMeasure d) := by
  have hw := vector_standard (d:=d) tag
  have ht : Measurable (WithLp.toLp 2 : Vec d → EuclideanSpace ℝ (Fin d)) := by fun_prop
  refine ⟨ht.comp_aemeasurable hw.aemeasurable, ?_⟩
  change (baseMeasure d).map (WithLp.toLp 2 ∘ fun ω => readVector ω tag) = _
  rw [← AEMeasurable.map_map_of_aemeasurable ht.aemeasurable hw.aemeasurable, hw.map_eq, map_pi_eq_stdGaussian]

theorem physical_base_array_standard {d p : ℕ} (t m : ℕ) :
    HasLaw (fun (ω : Realization d) (ij : Fin m × Fin d) =>
      ((source ω).step p t).base ij.1.val ij.2)
      (Measure.pi (fun _ : Fin m × Fin d => gaussianReal 0 1)) (baseMeasure d) := by
  apply indexed_cylinder_gaussian (fun ij : Fin m × Fin d => .inr (⟨p,.physicalBase t ij.1.val⟩,ij.2))
  intro i j h
  have h' := Sum.inr.inj h
  have hv := congrArg Prod.fst h'
  have hs := congrArg Prod.snd h'
  have htag : VectorTag.physicalBase (p:=p) t i.1.val =
      VectorTag.physicalBase (p:=p) t j.1.val := by exact Sigma.mk.inj_iff (β:=fun p => VectorTag p) |>.mp hv |>.2 |> eq_of_heq
  exact Prod.ext (Fin.ext (VectorTag.physicalBase.inj htag).2) hs

end
end ColdStartV13.VisitGaussianSupply
