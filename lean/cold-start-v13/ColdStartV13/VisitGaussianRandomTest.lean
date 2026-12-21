import ColdStartV13.VisitGaussianCutAction
namespace ColdStartV13.VisitGaussianRandomTest
open MeasureTheory ProbabilityTheory Finset Set
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth ColdStartV13.VisitAllGaussianEnergy
open ColdStartV13.VisitGaussianLeibniz ColdStartV13.VisitGaussianCutAction
open private ColdStartV13.GaussianSobolevGrowth.scaledDerivatives_smooth from ColdStartV13.GaussianSobolevGrowth
open scoped ContDiff
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι] {α β:Type} [Fintype α] [Fintype β]
local notation "E"=>V ι
omit [DecidableEq ι] in
theorem price_bound (F:β→E→ℝ) (G:α→E→ℝ) (hF:∀ j,Measurable (F j)) (hG:∀ i,MemLp (G i) 2 (gaussian ι))
    (C:ℝ) (h:∀ z,(∑ j,(F j z)^2)≤C*(∑ i,(G i z)^2)):
    (∀ j,MemLp (F j) 2 (gaussian ι)) ∧ (∑ j,price (F j))≤C*(∑ i,price (G i)):=by
  have hi:=integrable_finsetSum univ (fun i _=>(hG i).integrable_sq)
  have hf (j:β):MemLp (F j) 2 (gaussian ι):=by
    apply (memLp_two_iff_integrable_sq (hF j).aestronglyMeasurable).2
    apply (hi.const_mul C).mono' ((hF j).pow_const 2).aestronglyMeasurable
    refine ae_of_all _ (fun z=>?_ )
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (single_le_sum (s:=univ) (f:=fun j=>(F j z)^2) (fun _ _=>sq_nonneg _) (mem_univ j)).trans (h z)
  refine ⟨hf,?_⟩
  have H:=integral_mono (integrable_finsetSum univ (fun j _=>(hf j).integrable_sq)) (hi.const_mul C) h
  simpa only [integral_finsetSum (s:=univ) (fun j _=>(hf j).integrable_sq),integral_const_mul,
    integral_finsetSum (s:=univ) (fun i _=>(hG i).integrable_sq),price] using H

omit [DecidableEq ι] in
/-- Minkowski for random tested rows, in the form needed for unequal
Leibniz allocations. No loss for the number of terms. -/
theorem sum_price (F:α→β→E→ℝ) (hF:∀ b j,MemLp (F b j) 2 (gaussian ι))
    (W:α→ℝ) (hW:∀ b,0<W b) (M:ℝ) (h:∀ b,(∑ j,price (F b j))≤(W b)^2*M):
    (∑ j,price (fun z=>∑ b,F b j z))≤(∑ b,W b)^2*M:=by
  let S:=∑ b,W b
  have hS:0≤S:=sum_nonneg (fun b _=>(hW b).le)
  have row (j:β):price (fun z=>∑ b,F b j z)≤S*(∑ b,(W b)⁻¹*price (F b j)):=by
    have hi:=integrable_finsetSum univ (fun b _=>(hF b j).integrable_sq.const_mul ((W b)⁻¹))
    have H:=integral_mono ((memLp_finsetSum univ (fun b _=>hF b j)).integrable_sq) (hi.const_mul S) (fun z=>?_ )
    · simpa only [integral_const_mul,integral_finsetSum (s:=univ) (fun b _=>(hF b j).integrable_sq.const_mul ((W b)⁻¹)),price] using H
    · apply sum_sq_le_sum_mul_sum_of_sq_le_mul (s:=univ) (f:=W) (g:=fun b=>(W b)⁻¹*(F b j z)^2)
        (fun b _=>(hW b).le) (fun b _=>mul_nonneg (inv_nonneg.mpr (hW b).le) (sq_nonneg _))
      intro b _
      rw [←mul_assoc,mul_inv_cancel₀ (hW b).ne',one_mul]
  have H:=sum_le_sum (s:=univ) (fun j _=>row j)
  rw [←mul_sum,sum_comm] at H
  calc _ ≤ S*∑ b,(W b)⁻¹*(∑ j,price (F b j)):=by simpa only [mul_sum] using H
       _ ≤ S*∑ b,(W b)⁻¹*((W b)^2*M):=mul_le_mul_of_nonneg_left (sum_le_sum (fun b _=>mul_le_mul_of_nonneg_left (h b) (inv_nonneg.mpr (hW b).le))) hS
       _ = _:=by
         have h' (b:α):(W b)⁻¹*((W b)^2*M)=W b*M:=by field_simp
         simp_rw [h'];rw [←sum_mul];dsimp only [S];ring

/-- Genuine L² frame inequality against a nonconstant, possibly
unbounded tested field. Input and derivative labels stay inside the
integral; only differentiability, the deterministic split bound and
the actual lower-order tested energy enter. -/
theorem cut_integral {ρ:ℝ} (A:α→β→E→ℝ) (V:α→E→ℝ) (hA:∀ i j,ContDiff ℝ ∞ (A i j))
    (hV:∀ i,ContDiff ℝ ∞ (V i)) {n:ℕ} (b:Fin n→Bool) {C:ℝ}
    (h:∀ z,KernelBound ρ A (picks id b true).length z C)
    (hI:∀ (v:Fin (picks id b false).length→ι) i,MemLp (scaledDerivatives ρ (List.ofFn v) (V i)) 2 (gaussian ι)):
    (∀ w j,MemLp (cutTerm ρ A V b w j) 2 (gaussian ι)) ∧
    (∑ w:Fin n→ι,∑ j:β,price (cutTerm ρ A V b w j))≤
      C^2*(∑ v:Fin (picks id b false).length→ι,∑ i:α,price (scaledDerivatives ρ (List.ofFn v) (V i))):=by
  let F:=fun p:(Fin n→ι)×β=>cutTerm ρ A V b p.1 p.2
  let G:=fun p:(Fin (picks id b false).length→ι)×α=>scaledDerivatives ρ (List.ofFn p.1) (V p.2)
  have hf (p):Continuous (F p):=continuous_finsetSum univ (fun i _=>
    (ColdStartV13.GaussianSobolevGrowth.scaledDerivatives_smooth ρ _ (hA i p.2)).continuous.mul
      (ColdStartV13.GaussianSobolevGrowth.scaledDerivatives_smooth ρ _ (hV i)).continuous)
  have hh:=price_bound F G (fun p=>(hf p).measurable) (fun p=>hI p.1 p.2) (C^2) (by
    intro z;simpa only [Fintype.sum_prod_type,F,G] using term_point A V b z (h z))
  refine ⟨fun w j=>hh.1 (w,j),?_⟩
  simpa only [Fintype.sum_prod_type,F,G] using hh.2

end
end ColdStartV13.VisitGaussianRandomTest
#print axioms ColdStartV13.VisitGaussianRandomTest.sum_price
#print axioms ColdStartV13.VisitGaussianRandomTest.cut_integral
