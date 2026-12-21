import ColdStartV13.GaussianSobolevGrowth
open Finset
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open private ColdStartV13.GaussianSobolevGrowth.scaledDerivatives_smooth
  ColdStartV13.GaussianSobolevGrowth.scaled_partial_list_sum
  ColdStartV13.GaussianSobolevGrowth.partial_mul from ColdStartV13.GaussianSobolevGrowth
namespace ColdStartV13.SignedAngularLeibnizWords
noncomputable section

variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "W"=>V ι
local notation "∞ₛ" => ((⊤ : ENat) : WithTop ENat)

/-- Ordered choices of all differentiations between the two fields.
Repeated Gaussian directions remain distinct derivative slots. -/
def leibWords : List ι→List (List ι×List ι)
  | [] => [([],[])]
  | i::ds => ((leibWords ds).map (fun p=>(i::p.1,p.2)))++
    ((leibWords ds).map (fun p=>(p.1,i::p.2)))

omit [Fintype ι] [DecidableEq ι] in
theorem leibWords_len (ds:List ι):(leibWords ds).length=2^ds.length:=by
  induction ds with
  | nil => rfl
  | cons i ds ih => simp [leibWords,ih,pow_succ]; ring

omit [Fintype ι] [DecidableEq ι] in
theorem leibWords_degree (ds:List ι) (p:List ι×List ι) (hp:p∈leibWords ds):
    p.1.length+p.2.length=ds.length:=by
  induction ds generalizing p with
  | nil =>
    simp [leibWords] at hp
    subst p
    rfl
  | cons i ds ih =>
    simp only [leibWords,List.mem_append,List.mem_map] at hp
    rcases hp with ⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩
    · simp
      have h:=ih q hq
      omega
    · simp
      have h:=ih q hq
      omega

theorem product_words (ρ:ℝ) (f g:W→ℝ) (hf:ContDiff ℝ ∞ₛ f) (hg:ContDiff ℝ ∞ₛ g) (ds:List ι):
    scaledDerivatives ρ ds (f*g)=
      ((leibWords ds).map (fun p=>scaledDerivatives ρ p.1 f * scaledDerivatives ρ p.2 g)).sum:=by
  let C:=fun p:List ι×List ι=>scaledDerivatives ρ p.1 f * scaledDerivatives ρ p.2 g
  have hC(p:List ι×List ι):ContDiff ℝ ∞ₛ (C p):=
    (ColdStartV13.GaussianSobolevGrowth.scaledDerivatives_smooth ρ p.1 hf).mul (ColdStartV13.GaussianSobolevGrowth.scaledDerivatives_smooth ρ p.2 hg)
  induction ds with
  | nil => simp [scaledDerivatives,leibWords]
  | cons i ds ih =>
    change (fun z=>ρ*partialD i (scaledDerivatives ρ ds (f*g)) z)=_
    have ih':scaledDerivatives ρ ds (f*g)=((leibWords ds).map C).sum:=ih
    rw [ih',ColdStartV13.GaussianSobolevGrowth.scaled_partial_list_sum _ _ _ (fun c hc=>by obtain ⟨p,_,rfl⟩:=List.mem_map.mp hc; exact hC p)]
    simp only [List.map_map,leibWords,List.map_append,List.sum_append]
    have he(p:List ι×List ι):(fun z=>ρ*partialD i (C p) z)=C (i::p.1,p.2)+C (p.1,i::p.2):=by
      funext z
      unfold C
      change ρ*partialD i (fun x=>scaledDerivatives ρ p.1 f x*scaledDerivatives ρ p.2 g x) z=_
      rw [ColdStartV13.GaussianSobolevGrowth.partial_mul ((ColdStartV13.GaussianSobolevGrowth.scaledDerivatives_smooth ρ p.1 hf).differentiable (by simp) z)
        ((ColdStartV13.GaussianSobolevGrowth.scaledDerivatives_smooth ρ p.2 hg).differentiable (by simp) z) i]
      simp only [scaledDerivatives,Pi.mul_apply,Pi.add_apply]
      ring
    change ((leibWords ds).map (fun p z=>ρ*partialD i (C p) z)).sum=
      ((leibWords ds).map (fun p=>C (i::p.1,p.2))).sum+
      ((leibWords ds).map (fun p=>C (p.1,i::p.2))).sum
    have hfun:(fun p z=>ρ*partialD i (C p) z)=(fun p=>C (i::p.1,p.2)+C (p.1,i::p.2)):=funext he
    rw [hfun]
    exact List.sum_map_add
end
end ColdStartV13.SignedAngularLeibnizWords
#print axioms ColdStartV13.SignedAngularLeibnizWords.product_words

