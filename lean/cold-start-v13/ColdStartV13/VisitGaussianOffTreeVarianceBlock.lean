import ColdStartV13.VisitGaussianOffTreeFreshHistory
import ColdStartV13.VisitRankOneGaussian
import ColdStartV13.ForceTree

namespace ColdStartV13.VisitGaussianOffTreeVarianceBlock
open MeasureTheory ProbabilityTheory Finset WithLp
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGaussianOffTreeFreshHistory (retain)
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)
local notation "γ" => stdGaussian E

/-- The law normal c has mean zero and covariance c²I, including the terminal c=0. -/
def normal (c : ℝ) : Measure E := Measure.map (fun z : E => c • z) γ

instance (c : ℝ) : IsProbabilityMeasure (normal (d:=d) c) := by
  rw [normal,Measure.isProbabilityMeasure_map_iff (by fun_prop)]
  infer_instance

private theorem char (c : ℝ) (t : E) :
    charFun (normal c) t = Complex.exp (-((c^2*‖t‖^2:ℝ):ℂ)/2) := by
  rw [normal,charFun_map_smul,charFun_stdGaussian,norm_smul,Real.norm_eq_abs,
    ←Complex.ofReal_pow,mul_pow,sq_abs]

theorem normal_one : normal (d:=d) 1 = γ := by simp [normal]
theorem normal_zero : normal (d:=d) 0 = Measure.dirac 0 := by simp [normal]

/-- Weighted sum of the actual disjoint centered Gaussian return blocks.
The coefficients may vanish; at terminal depth this is the Dirac law. -/
theorem sum_law {I : Type*} [Fintype I] (a c : I → ℝ) :
    (Measure.pi fun j=>normal (d:=d) (c j)).map (fun z => ∑ j,a j • z j) =
      normal (Real.sqrt (∑ j,(a j*c j)^2)) := by
  let P := Measure.pi fun j => normal (d:=d) (c j)
  let s := ∑ j,(a j*c j)^2
  have hs : 0≤s := Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hm(j:I):(normal (d:=d) (c j)).map (fun z:E=>a j • z)=normal (a j*c j) := by
    unfold normal
    have h₁ : Measurable (fun z : E=>a j • z) := by fun_prop
    have h₂ : Measurable (fun z : E=>c j • z) := by fun_prop
    rw [Measure.map_map h₁ h₂]
    simp only [Function.comp_def,smul_smul]
  have hp : P.map (fun z : I → E => fun j => a j • z j) =
      Measure.pi (fun j=>normal (d:=d) (a j*c j)) := by
    let : ∀j, SigmaFinite ((normal (d:=d) (c j)).map (fun z:E=>a j • z)) := by
      intro j
      rw [hm]
      infer_instance
    rw [Measure.pi_map_pi (fun j=>(by fun_prop : Measurable (fun z:E=>a j • z)).aemeasurable)]
    simp only [hm]
  change P.map (fun z : I → E => ∑ j,a j • z j) = normal (Real.sqrt s)
  rw [show (fun z : I → E => ∑ j,a j • z j) =
      (fun y : I → E => ∑ j,y j) ∘ (fun z j=>a j • z j) from rfl,
    ←Measure.map_map (by fun_prop) (by fun_prop),hp]
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_map_sum_pi_eq_prod,char,Real.sq_sqrt hs,Finset.prod_apply]
  simp_rw [char,←Complex.exp_sum]
  congr 1
  simp only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_sum,s,
    Finset.sum_neg_distrib,←Finset.sum_mul,←Finset.sum_div]

/-- All centered returns of the original child list can be exposed
simultaneously, keeping the exact past. Input cylinders are indexed by
the original sibling labels and may have different finite address types. -/
theorem retain_children {H I : Type*} [MeasurableSpace H] [Fintype I]
    {T : I → Type*} [∀ j,MeasurableSpace (T j)]
    (μ : Measure H) [IsProbabilityMeasure μ]
    (P : (j:I) → Measure (T j)) [∀j,IsProbabilityMeasure (P j)]
    (c : I→ℝ) (U : (j:I) → H × T j → E)
    (hU : ∀j,Measurable (U j))
    (hLaw : ∀h j,(P j).map (fun z=>U j (h,z))=normal (c j)) :
    (μ.prod (Measure.pi P)).map
      (fun p=>(p.1,fun j=>U j (p.1,p.2 j))) =
      μ.prod (Measure.pi (fun j=>normal (c j))) := by
  apply retain
  · apply measurable_pi_iff.mpr
    intro j
    exact (hU j).comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  · intro h
    let : ∀j,SigmaFinite ((P j).map (fun z=>U j (h,z))) := by
      intro j
      rw [hLaw]
      infer_instance
    have hEval (j : I) : AEMeasurable (fun z : T j=>U j (h,z)) (P j) :=
      ((hU j).comp (measurable_const.prodMk measurable_id)).aemeasurable
    change (Measure.pi P).map (fun (z : (j:I)→T j) j=>U j (h,z j))=_
    rw [Measure.pi_map_pi hEval]
    simp only [hLaw]

/-- Original normalized shift row, including the distinct last N label.
This is the actual covariance calculation before recursive induction. -/
theorem shift_coefficients {I : Type*} [Fintype I]
    (b speed : I→ℝ) {r ω v : ℝ} (hr : 0<r) (hω : 0<ω) (hv : 0≤v)
    (hRad : 0≤ω^2-v*(∑ j,(b j/speed j)^2)/r^2) :
    let a : Option I→ℝ := fun j=>match j with
      | some j => b j/(r*ω)
      | none => Real.sqrt (ω^2-v*(∑ j,(b j/speed j)^2)/r^2)/ω
    let c : Option I→ℝ := fun j=>match j with
      | some j => Real.sqrt v/speed j
      | none => 1
    (∑ j,(a j*c j)^2)=1 := by
  intro a c
  rw [Fintype.sum_option]
  change ((Real.sqrt (ω^2-v*(∑ j,(b j/speed j)^2)/r^2)/ω)*1)^2+
    (∑ j,(b j/(r*ω)*(Real.sqrt v/speed j))^2)=1
  rw [mul_one,div_pow,Real.sq_sqrt hRad]
  have hf (j:I) :
      (b j / (r * ω) * (Real.sqrt v / speed j))^2 =
        (v/(r^2*ω^2)) * (b j/speed j)^2 := by
    rw [mul_pow,div_pow,div_pow,mul_pow,Real.sq_sqrt hv,div_pow]
    ring
  simp_rw [hf,←Finset.mul_sum]
  field_simp [hr.ne',hω.ne']
  ring

/-- Exact printed successor covariance, with original outputWeight.
The none entry is the actual end G* from the same visited clock. -/
theorem end_coefficients {I : Type*} [Fintype I] (w : I→ℝ) (k : ℕ) {δ : ℝ} (hδ : 0<δ)
    (hv : 0≤ForceTree.noiseVariance w k) :
    let a : Option I→ℝ := fun j=>match j with | some j=>w j | none=> -δ⁻¹
    let c : Option I→ℝ := fun j=>match j with
      | some _=> Real.sqrt (ForceTree.noiseVariance w k)/δ
      | none=>1
    (∑ j,(a j*c j)^2) = ForceTree.noiseVariance w (k+1)/δ^2 := by
  intro a c
  rw [Fintype.sum_option,ForceTree.noiseVariance,ForceTree.sqMass]
  simp only [a,c,mul_one,neg_sq,inv_pow,mul_pow,div_pow,Real.sq_sqrt hv,←Finset.sum_mul]
  field_simp [hδ.ne']
end
end ColdStartV13.VisitGaussianOffTreeVarianceBlock
#print axioms ColdStartV13.VisitGaussianOffTreeVarianceBlock.sum_law
#print axioms ColdStartV13.VisitGaussianOffTreeVarianceBlock.retain_children
#print axioms ColdStartV13.VisitGaussianOffTreeVarianceBlock.shift_coefficients
#print axioms ColdStartV13.VisitGaussianOffTreeVarianceBlock.end_coefficients
