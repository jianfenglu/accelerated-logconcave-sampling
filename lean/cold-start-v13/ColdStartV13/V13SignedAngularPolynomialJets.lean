import ColdStartV13.V13SignedAngularLeibnizWords
open Finset
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.SignedAngularLeibnizWords
open private ColdStartV13.GaussianSobolevGrowth.partial_const_mul
  ColdStartV13.GaussianSobolevGrowth.scaledDerivatives_smooth
  ColdStartV13.GaussianSobolevGrowth.growth_list_sum
  ColdStartV13.GaussianSobolevGrowth.growth_finset_sum
  ColdStartV13.GaussianSobolevGrowth.adjoint_growth
  from ColdStartV13.GaussianSobolevGrowth
namespace ColdStartV13.SignedAngularPolynomialJets
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "W"=>V ι
local notation "∞ₛ" => ((⊤ : ENat) : WithTop ENat)

def growthJets (ρ:ℝ) (f:W→ℝ) : Prop :=
  ∀ ds:List ι,PolyGrowth (scaledDerivatives ρ ds f)

theorem growthJets_mul {ρ:ℝ} {f g:W→ℝ} (hf:ContDiff ℝ ∞ₛ f) (hg:ContDiff ℝ ∞ₛ g)
    (hF:growthJets ρ f) (hG:growthJets ρ g) : growthJets ρ (f*g):=by
  intro ds
  rw [product_words ρ f g hf hg ds]
  apply ColdStartV13.GaussianSobolevGrowth.growth_list_sum
  intro t ht
  obtain ⟨p,_,rfl⟩:=List.mem_map.mp ht
  exact (hF p.1).mul (hG p.2)

theorem append_derivative (ρ:ℝ) (ds dt:List ι) (f:W→ℝ):
    scaledDerivatives ρ ds (scaledDerivatives ρ dt f)=scaledDerivatives ρ (ds++dt) f:=by
  induction ds with
  | nil => rfl
  | cons i ds ih =>simp only [scaledDerivatives,List.cons_append,ih]

theorem growthJets_after {ρ:ℝ} {f:W→ℝ} (hF:growthJets ρ f) (ds:List ι):
    growthJets ρ (scaledDerivatives ρ ds f):=by
  intro dt
  rw [append_derivative]
  exact hF (dt++ds)

theorem growthJets_partials {ρ:ℝ} (hρ:ρ≠0) {f:W→ℝ} (hF:growthJets ρ f) (i:ι):
    PolyGrowth (partialD i f):=by
  have h:(fun z=>ρ⁻¹*scaledDerivatives ρ [i] f z)=partialD i f:=by
    funext z
    simp only [scaledDerivatives,←mul_assoc,inv_mul_cancel₀ hρ,one_mul]
  exact h ▸ ((growth_const ρ⁻¹).mul (hF [i]))

theorem growthJets_GrowthTwo {ρ:ℝ} (hρ:ρ≠0) {f:W→ℝ} (hf:ContDiff ℝ ∞ₛ f)
    (hF:growthJets ρ f):GrowthTwo f:=by
  refine ⟨hF [],fun i=>growthJets_partials hρ hF i,fun k i=>?_⟩
  let U:=scaledDerivatives ρ [i] f
  have hU:ContDiff ℝ ∞ₛ U:=ColdStartV13.GaussianSobolevGrowth.scaledDerivatives_smooth ρ [i] hf
  have hp:(fun z=>ρ⁻¹*U z)=partialD i f:=by
    funext z
    simp only [U,scaledDerivatives,←mul_assoc,inv_mul_cancel₀ hρ,one_mul]
  have h:(fun z=>ρ⁻¹*(ρ⁻¹*scaledDerivatives ρ [k,i] f z))=partialD k (partialD i f):=by
    rw [←hp]
    funext z
    rw [ColdStartV13.GaussianSobolevGrowth.partial_const_mul k z (hU.differentiable (by simp) z)]
    change ρ⁻¹*(ρ⁻¹*(ρ*partialD k U z))=ρ⁻¹*partialD k U z
    rw [←mul_assoc ρ⁻¹ ρ _,inv_mul_cancel₀ hρ,one_mul]
  exact h ▸ ((growth_const ρ⁻¹).mul ((growth_const ρ⁻¹).mul (hF [k,i])))

theorem growthJets_projection {ρ:ℝ} (U:ι→W→ℝ) (hU:∀j,growthJets ρ (U j))
    (ds:List ι) : ∀ f∈projectionTerms ρ ds U,growthJets ρ f:=by
  induction ds with
  | nil => simp [projectionTerms]
  | cons i ds ih =>
    intro f hf
    simp only [projectionTerms,List.mem_cons,List.mem_map] at hf
    rcases hf with h | ⟨g,hg,rfl⟩
    · subst f
      exact growthJets_after (hU i) ds
    · exact growthJets_after (ih g hg) [i]

/-- No Gaussian mark needs an extra integrability premise after a
scaled divergence. Each finite jet still has polynomial growth. -/
theorem growthJets_divergence {ρ:ℝ} (hρ:ρ≠0) (U:ι→W→ℝ)
    (hU:∀i,ContDiff ℝ ∞ₛ (U i)) (hG:∀i,growthJets ρ (U i)):
    growthJets ρ (fun z=>ρ*divergence U z):=by
  intro ds
  rw [scaled_divergence_iterated_commutator U hU ρ ds]
  let V:=fun j=>scaledDerivatives ρ ds (U j)
  let P:=(projectionTerms ρ ds U).sum
  have hV:PolyGrowth (divergence V):=
    ColdStartV13.GaussianSobolevGrowth.growth_finset_sum _ _
      (fun j _=>ColdStartV13.GaussianSobolevGrowth.adjoint_growth (hG j ds)
        (growthJets_partials hρ (growthJets_after (hG j) ds) j))
  have hP:PolyGrowth P:=ColdStartV13.GaussianSobolevGrowth.growth_list_sum _
    (fun f hf=>(growthJets_projection U hG ds f hf) [])
  exact ((growth_const ρ).mul hV).add ((growth_const (ρ^2)).mul hP)
end
end ColdStartV13.SignedAngularPolynomialJets
#print axioms ColdStartV13.SignedAngularPolynomialJets.growthJets_mul
#print axioms ColdStartV13.SignedAngularPolynomialJets.growthJets_GrowthTwo
#print axioms ColdStartV13.SignedAngularPolynomialJets.growthJets_divergence

