import ColdStartV13.VisitGaussianOffTreeVarianceBlock
import ColdStartV13.VisitGaussianOffTreeCompareVisit
import ColdStartV13.VisitStorageBridge

namespace ColdStartV13.VisitGaussianOffTreeReferenceLaw
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitController ColdStartV13.VisitStorageBridge
open ColdStartV13.VisitGaussianOffTreeVarianceBlock ColdStartV13.VisitGaussianOffTreeCompareVisit
open Set MeasureTheory ProbabilityTheory Finset WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)
local notation "γ" => stdGaussian E

/-- The manuscript's exact reference shift even if the child variance
is zero. Its last coordinate is the original shift innovation, not the
auxiliary input G. -/
def shift {I : Type*} [Fintype I] (B : I→ℝ) (r ω v D : ℝ) (z : (I→E)×E) : E :=
  (r*ω)⁻¹ • ((∑ j,B j • z.1 j)+(r*Real.sqrt (ω^2-v*D^2)) • z.2)

theorem law {I : Type*} [Fintype I] (B speed : I→ℝ) {r ω v D : ℝ}
    (hr : 0<r) (hω : 0<ω) (hv : 0≤v)
    (hD : D^2=(∑ j,(B j/speed j)^2)/r^2) (hRad : 0≤ω^2-v*D^2) :
    ((Measure.pi (fun j=>normal (d:=d) (Real.sqrt v/speed j))).prod γ).map
      (shift B r ω v D) = γ := by
  let c : Option I→ℝ := fun j=>match j with | some j=>Real.sqrt v/speed j | none=>1
  let a : Option I→ℝ := fun j=>match j with
    | some j=>B j/(r*ω)
    | none=>Real.sqrt (ω^2-v*D^2)/ω
  let A := MeasurableEquiv.piOptionEquivProd (fun _ : Option I=>E)
  have N : ((Measure.pi (fun j=>normal (d:=d) (Real.sqrt v/speed j))).prod γ).map A.symm =
      Measure.pi (fun j=>normal (c j)) := by
    simpa only [A,c,normal_one] using
      Measure.pi_map_piOptionEquivProd (fun j=>normal (d:=d) (c j))
  have hV : v*D^2=v*(∑ j,(B j/speed j)^2)/r^2 := by rw [hD,mul_div_assoc]
  let a₀ : Option I→ℝ := fun j=>match j with
    | some j=>B j/(r*ω)
    | none=>Real.sqrt (ω^2-v*(∑ j,(B j/speed j)^2)/r^2)/ω
  have h0 : (∑ j,(a₀ j*c j)^2)=1 :=
    shift_coefficients B speed hr hω hv (by simpa only [←hV] using hRad)
  have coeff : (∑ j,(a j*c j)^2)=1 := by
    refine (Finset.sum_congr rfl ?_).trans h0
    intro j _
    cases j with
    | none => simp only [a,a₀,hV]
    | some j => rfl
  have hEq : shift (d:=d) B r ω v D = (fun z : Option I→E=>∑ j,a j • z j) ∘ A.symm := by
    funext z
    simp only [shift,Function.comp_apply,Fintype.sum_option,a,A,smul_add,Finset.smul_sum,smul_smul]
    have ho : (r*ω)⁻¹*(r*Real.sqrt (ω^2-v*D^2))=Real.sqrt (ω^2-v*D^2)/ω := by
      field_simp [hr.ne',hω.ne']
    simp only [ho,div_eq_mul_inv]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm]
    rfl
  rw [hEq,←Measure.map_map (by fun_prop) A.symm.measurable,N,sum_law,coeff,Real.sqrt_one,normal_one]

/-- Independently expose every centered reference return, the distinct
shift innovation N, and leave the original sitting auxiliary G untouched.
Only the W-coordinate is recombined. Keeping this source product in
order is required for the same-tape RMS insertion. -/
theorem fresh_pair {I : Type*} [Fintype I]
    {T : I→Type*} [∀ j,MeasurableSpace (T j)]
    (P : (j:I)→Measure (T j)) [∀ j,IsProbabilityMeasure (P j)]
    (child : (j:I)→T j→E) (hM : ∀ j,Measurable (child j))
    (B speed : I→ℝ) {r ω v D : ℝ} (hr : 0<r) (hω : 0<ω) (hv : 0≤v)
    (hD : D^2=(∑ j,(B j/speed j)^2)/r^2) (hRad : 0≤ω^2-v*D^2)
    (hLaw : ∀ j,(P j).map (child j)=normal (Real.sqrt v/speed j)) :
    (((Measure.pi P).prod γ).prod γ).map
      (fun z=> (shift B r ω v D (fun j=>child j (z.1.1 j),z.1.2),z.2)) =
      Measure.prod γ γ := by
  let h := fun z : (j:I)→T j => fun j=>child j (z j)
  have hm : Measurable h :=
    measurable_pi_iff.mpr (fun j=>(hM j).comp (measurable_pi_apply j))
  have hP : (Measure.pi P).map h = Measure.pi (fun j=>normal (Real.sqrt v/speed j)) := by
    let : ∀ j,SigmaFinite ((P j).map (child j)) := by
      intro j
      rw [hLaw]
      infer_instance
    rw [Measure.pi_map_pi (fun j=>(hM j).aemeasurable)]
    exact congrArg Measure.pi (funext hLaw)
  have hSh : Measurable (shift (d:=d) B r ω v D) := by unfold shift; fun_prop
  let F := (shift (d:=d) B r ω v D) ∘ Prod.map h id
  change (((Measure.pi P).prod γ).prod γ).map (Prod.map F id) = _
  rw [←Measure.map_prod_map _ _ (hSh.comp (hm.prodMap measurable_id)) measurable_id,Measure.map_id]
  rw [←Measure.map_map hSh (hm.prodMap measurable_id),
    ←Measure.map_prod_map _ _ hm measurable_id,Measure.map_id,hP,law B speed hr hω hv hD hRad]
end
end ColdStartV13.VisitGaussianOffTreeReferenceLaw
#print axioms ColdStartV13.VisitGaussianOffTreeReferenceLaw.fresh_pair
