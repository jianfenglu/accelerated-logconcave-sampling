import ColdStartV13.VisitArrayConditioning
import ColdStartV13.VisitGaussianSupply

namespace ColdStartV13.VisitMeanForceGaussianPairRows
open MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.VisitArrayConditioning
noncomputable section
variable {m n k d : ℕ}

def role (j : Fin m ↪ (Fin n ⊕ Fin k)) (ij : Fin m×Fin d) :
    (Fin n×Fin d) ⊕ (Fin k×Fin d) :=
  (j ij.1).elim (fun a=>.inl (a,ij.2)) (fun a=>.inr (a,ij.2))

theorem role_injective (j : Fin m ↪ (Fin n ⊕ Fin k)) : Function.Injective (role (d:=d) j) := by
  let g : (Fin n×Fin d) ⊕ (Fin k×Fin d) → Fin n⊕Fin k := Sum.map Prod.fst Prod.fst
  let r : (Fin n×Fin d) ⊕ (Fin k×Fin d) → Fin d := Sum.elim Prod.snd Prod.snd
  have hg (x : Fin m×Fin d) : g (role j x)=j x.1 := by
    unfold g role
    cases j x.1 <;> rfl
  have hr (x : Fin m×Fin d) : r (role j x)=x.2 := by
    unfold r role
    cases j x.1 <;> rfl
  intro x y h
  exact Prod.ext (j.injective ((hg x).symm.trans ((congrArg g h).trans (hg y))))
    ((hr x).symm.trans ((congrArg r h).trans (hr y)))

def gather (j : Fin m ↪ (Fin n ⊕ Fin k))
    (z : ArraySpace n d × ArraySpace k d) : ArraySpace m d :=
  toLp 2 (fun ij : Fin m×Fin d=>
    (role j ij).elim (fun a=>z.1 a) (fun a=>z.2 a))

theorem gather_measurable (j : Fin m ↪ (Fin n ⊕ Fin k)) : Measurable (gather (d:=d) j) := by
  unfold gather
  apply Measurable.comp (by fun_prop)
  apply measurable_pi_iff.mpr
  intro ij
  cases h : role j ij with
  | inl a => exact (by fun_prop : Measurable (fun z : ArraySpace n d×ArraySpace k d=>z.1 a))
  | inr a => exact (by fun_prop : Measurable (fun z : ArraySpace n d×ArraySpace k d=>z.2 a))

/-- Selecting distinct scalar addresses from the two original
independent standard Gaussian arrays again gives the standard array
in exactly those addresses, not only matching covariance. -/
theorem actual (j : Fin m ↪ (Fin n ⊕ Fin k)) :
    (((stdGaussian (ArraySpace n d)).prod (stdGaussian (ArraySpace k d))).map (gather j))=
      stdGaussian (ArraySpace m d) := by
  let U := Fin n×Fin d
  let V := Fin k×Fin d
  let W := Fin m×Fin d
  let P := fun _ : U ⊕ V=>ℝ
  let γ := gaussianReal 0 1
  let νU := Measure.pi (fun _ : U=>γ)
  let νV := Measure.pi (fun _ : V=>γ)
  let ν := Measure.pi (fun _ : U⊕V=>γ)
  let T := (MeasurableEquiv.sumPiEquivProdPi P).symm
  let l : (U→ℝ)→ArraySpace n d := toLp 2
  let r : (V→ℝ)→ArraySpace k d := toLp 2
  let b : (W→ℝ)→ArraySpace m d := toLp 2
  let E := Prod.map l r
  let R := fun z : (U⊕V→ℝ)=>fun i : W=>z (role j i)
  have hl : Measurable l := by unfold l;fun_prop
  have hr : Measurable r := by unfold r;fun_prop
  have hb : Measurable b := by unfold b;fun_prop
  have hE : Measurable E := hl.prodMap hr
  have hR : Measurable R := measurable_pi_iff.mpr (fun _=>measurable_pi_apply _)
  have hT : (νU.prod νV).map T=ν :=
    (measurePreserving_sumPiEquivProdPi_symm (X:=P) (fun _=>γ)).map_eq
  have hSelect : ν.map R=Measure.pi (fun _ : W=>γ) := by
    have h := Measure.map_infinitePi_infinitePi_of_inj
      (P:=fun _ : U⊕V=>γ) (role_injective (d:=d) j)
    simpa only [Measure.infinitePi_eq_pi] using h
  have hComp : gather j ∘ E=(b ∘ R) ∘ T := by
    funext z
    apply congrArg (toLp 2)
    funext ij
    change (role j ij).elim (fun a=>z.1 a) (fun a=>z.2 a)=T z (role j ij)
    cases (role j ij) <;> rfl
  have hProd : (νU.prod νV).map E=
      (stdGaussian (ArraySpace n d)).prod (stdGaussian (ArraySpace k d)) := by
    unfold E
    rw [←Measure.map_prod_map _ _ hl hr]
    exact congrArg₂ Measure.prod (map_pi_eq_stdGaussian (ι:=U)) (map_pi_eq_stdGaussian (ι:=V))
  rw [←hProd,Measure.map_map (gather_measurable j) hE,hComp,←Measure.map_map (hb.comp hR) T.measurable,
    hT,←Measure.map_map hb hR,hSelect]
  exact map_pi_eq_stdGaussian (ι:=W)

#print axioms role_injective
#print axioms actual
end
end ColdStartV13.VisitMeanForceGaussianPairRows
