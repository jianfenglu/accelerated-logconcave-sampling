import ColdStartV13.VisitFreshActualSkew
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal
namespace ColdStartV13.VisitFreshAutonomy
open ColdStartV13.GainLinearGrowthFlow
noncomputable section
variable {W H : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
private local instance : CompleteSpace W := FiniteDimensional.complete ℝ W

/-- Uniqueness gives the actual time-translation identity near zero, even for
the endpoint t=1 (the flow is built on the larger open clock). The field
itself, not an abstract residual, is the direction in the derivative. -/
theorem commutes (V : W→W) (hV : ContDiff ℝ 1 V) (Ψ : ℝ→W→W) (h0 : ∀ z, Ψ 0 z=z)
    (hder : ∀ t∈Ioo (-1:ℝ) 2, ∀ z, HasDerivAt (fun u=>Ψ u z) (V (Ψ t z)) t)
    (t : ℝ) (ht : t∈Icc 0 1) (hd : Differentiable ℝ (Ψ t)) (z : W) :
    fderiv ℝ (Ψ t) z (V z) = V (Ψ t z) := by
  have hs (b : ℝ) (hb : b∈Ioo (-(1/2):ℝ) (1/2)) :
      Ψ t (Ψ b z)=Ψ (t+b) z := by
    let α := fun u:ℝ=>Ψ u (Ψ b z)
    let β := fun u:ℝ=>Ψ (u+b) z
    have hα (u : ℝ) (hu : u∈Icc 0 t) : HasDerivWithinAt α (V (α u)) (Icc 0 t) u := by
      have hI : u∈Ioo (-1:ℝ) 2 := ⟨by linarith [hu.1],by linarith [hu.2,ht.2]⟩
      exact (hder u hI (Ψ b z)).hasDerivWithinAt
    have hβ (u : ℝ) (hu : u∈Icc 0 t) : HasDerivWithinAt β (V (β u)) (Icc 0 t) u := by
      have hI : u+b∈Ioo (-1:ℝ) 2 := ⟨by linarith [hu.1,hb.1],by linarith [hu.2,ht.2,hb.2]⟩
      have hu' : HasDerivAt (fun v : ℝ=>v+b) 1 u := (hasDerivAt_id u).add_const b
      simpa [β,Function.comp_def] using ((hder (u+b) hI z).scomp u hu').hasDerivWithinAt (s:=Icc 0 t)
    have hf : α 0=β 0 := by simp [α,β,h0]
    exact autonomous_unique V hV ht.1 hα hβ hf (right_mem_Icc.mpr ht.1)
  have he : (fun b=>Ψ t (Ψ b z)) =ᶠ[𝓝 0] (fun b=>Ψ (t+b) z) := by
    filter_upwards [Ioo_mem_nhds (show -(1/2:ℝ)<0 by norm_num) (show (0:ℝ)<1/2 by norm_num)] with b hb
    exact hs b hb
  have hD := (hd (Ψ 0 z)).hasFDerivAt.comp_hasDerivAt 0 (hder 0 (by constructor <;> norm_num) z)
  have hI : t∈Ioo (-1:ℝ) 2 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have ht' : HasDerivAt (fun b : ℝ=>t+b) 1 0 := (hasDerivAt_id 0).const_add t
  have hDt : HasDerivAt (fun b=>Ψ (t+b) z) (V (Ψ t z)) 0 := by
    simpa [Function.comp_def] using (hder (t+0) (by simpa using hI) z).scomp 0 ht'
  simpa [h0] using (hD.congr_of_eventuallyEq he.symm).unique hDt

omit [FiniteDimensional ℝ W] in
/-- Autonomy also holds after the literal readouts (identity or scalar gain
in the first row), and subtracting the comparator produces exactly signed
Δ = dot D - D_V D. -/
theorem residual (V : W→W) (Ψ : W→W) (χ Φ : W→H) (dΦ : W→H) (z : W)
    (hΨ : DifferentiableAt ℝ Ψ z) (hχ : DifferentiableAt ℝ χ (Ψ z)) (hΦ : DifferentiableAt ℝ Φ z)
    (hAut : fderiv ℝ Ψ z (V z)=V (Ψ z)) :
    let P := χ ∘ Ψ
    let dP := fun a=>fderiv ℝ χ (Ψ a) (V (Ψ a))
    dΦ z-fderiv ℝ Φ z (V z)=(dΦ z-dP z)-fderiv ℝ (fun a=>Φ a-P a) z (V z) := by
  intro P dP
  have hP : DifferentiableAt ℝ P z := hχ.comp z hΨ
  have he : fderiv ℝ P z (V z)=dP z := by
    rw [show fderiv ℝ P z=(fderiv ℝ χ (Ψ z)).comp (fderiv ℝ Ψ z) from fderiv_comp z hχ hΨ]
    simp [dP,hAut]
  rw [fderiv_fun_sub hΦ hP,sub_apply,he]
  abel
#print axioms commutes
#print axioms residual
end
end ColdStartV13.VisitFreshAutonomy
