import ColdStartV13.VisitCoefficientPricedBochner
/-! Stack the actual row Bochner bounds before paying. A single integrable
positive majorant h_* of the physically tested costs supplies every form
domain condition, without charging the number of output coordinates. -/
namespace ColdStartV13.VisitCoefficientStackedBochner
open MeasureTheory ProbabilityTheory Finset
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitCoefficientGlobalBochner ColdStartV13.VisitCoefficientProjectedBochner
open ColdStartV13.VisitCoefficientTwoRows ColdStartV13.VisitCoefficientPricedBochner
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientArrayCurvature
open ColdStartV13.VisitCoefficientLieDivergence
open private cost_cont from ColdStartV13.VisitCoefficientGlobalBochner
noncomputable section
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

theorem cost_nonneg (C : Matrix I J ℝ) (L c : ℝ) (hL : 0≤L) (f : J→V I→ℝ) (y : V I) :
    0≤cost C L c f y := by unfold cost;positivity

theorem natural_domain (C : Matrix I J ℝ) (L c : ℝ) (hL : 0<L) (hc : 0<c)
    (f : J→V I→ℝ) (hf : ∀ a,ContDiff ℝ 2 (f a)) (law : Measure (V I))
    (hcost : Integrable (cost C L c f) law) :
    (∀ a,Integrable (fun y=>(f a y)^2) law) ∧
    (∀ a b,Integrable (fun y=>(fderiv ℝ (f a) y (dir C b))^2) law) := by
  have hcoef : 0<L*c^2 := by positivity
  constructor
  · intro a
    apply (hcost.const_mul (L*c^2)⁻¹).mono' ((hf a).continuous.pow 2).aestronglyMeasurable
    apply ae_of_all;intro y
    change ‖(f a y)^2‖≤_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    apply (_root_.le_inv_mul_iff₀ hcoef).mpr
    unfold cost
    have h := single_le_sum (s:=univ) (f:=fun i=>(f i y)^2) (fun _ _=>sq_nonneg _) (mem_univ a)
    exact (mul_le_mul_of_nonneg_left h hcoef.le).trans (le_add_of_nonneg_right (by positivity))
  · intro a b
    have hdf := ((hf a).continuous_fderiv (by norm_num)).clm_apply (continuous_const (y:=dir C b))
    apply hcost.mono' (hdf.pow 2).aestronglyMeasurable
    apply ae_of_all;intro y
    change ‖(fderiv ℝ (f a) y (dir C b))^2‖≤_
    rw [Real.norm_of_nonneg (sq_nonneg _),←restricted_entry]
    unfold cost
    have h := single_le_sum (s:=univ) (f:=fun j=>((jac f y*C) a j)^2) (fun _ _=>sq_nonneg _) (mem_univ b)
    have h' := single_le_sum (s:=univ) (f:=fun i=>∑ j,((jac f y*C) i j)^2)
      (fun _ _=>sum_nonneg (fun _ _=>sq_nonneg _)) (mem_univ a)
    exact (h.trans h').trans (le_add_of_nonneg_left (by positivity))

variable {m d : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace m d

set_option maxHeartbeats 700000 in
theorem actual_stack {O J K : Type*} [Fintype O] [Fintype J] [Fintype K]
    (μ : Measure X) [IsProbabilityMeasure μ] {β p : ℝ} (hb : 0<β) (hp : 0≤p)
    (hβ : β^2=p/(1+p)) (e : Fin m→ℝ) (he : (∑ i,e i^2)=β^2)
    (C : Matrix (Fin m×Fin d) J ℝ) (D : Matrix (Fin m×Fin d) K ℝ) (c b : ℝ) (hc : 0<c) (hb' : 0<b)
    (hC : ∀ v : J→ℝ, (∑ i,(∑ a,C i a*v a)^2)≤c^2*∑ a,(v a)^2)
    (hD : ∀ v : K→ℝ, (∑ i,(∑ a,D i a*v a)^2)≤b^2*∑ a,(v a)^2)
    (f : O→J→Y→ℝ) (g : O→K→Y→ℝ) (B : O→Y→ℝ)
    (hf : ∀ i a,ContDiff ℝ 2 (f i a)) (hg : ∀ i a,ContDiff ℝ 2 (g i a))
    (hmB : ∀ i,Continuous (B i)) (H : Y→ℝ) :
    let law := (sourceRetainedJoint μ (axis β e) β).fst
    let U := fun i x=> B i x-rowAdjoint (arrayV μ β e) (assemble C (f i)-assemble D (g i)) x
    Integrable H law →
    (∀ y,(∑ i,((B i y)^2+cost C (1+p) c (f i) y+cost D (1+p) b (g i) y))≤H y) →
    Integrable (fun y=>∑ i,(U i y)^2) law ∧ (∫ y,(∑ i,(U i y)^2) ∂law)≤3*∫ y,H y ∂law := by
  intro law U hHi hHt
  let A := fun i=>cost C (1+p) c (f i)
  let G := fun i=>cost D (1+p) b (g i)
  let W := fun i y=>(B i y)^2+A i y+G i y
  have hL : 0<1+p := by linarith
  have ha (i : O) (y : Y) : 0≤A i y := cost_nonneg _ _ _ hL.le _ _
  have hg' (i : O) (y : Y) : 0≤G i y := cost_nonneg _ _ _ hL.le _ _
  have hw (i : O) (y : Y) : 0≤W i y := add_nonneg (add_nonneg (sq_nonneg _) (ha i y)) (hg' i y)
  have hWi (i : O) (y : Y) : W i y≤H y := (single_le_sum (fun j _=> hw j y) (mem_univ i)).trans (hHt y)
  have hi (i : O) : Integrable (fun y=>(B i y)^2) law ∧ Integrable (A i) law ∧ Integrable (G i) law := by
    refine ⟨hHi.mono' ((hmB i).pow 2).aestronglyMeasurable ?_,
      hHi.mono' (cost_cont _ _ _ _ (hf i)).aestronglyMeasurable ?_,
      hHi.mono' (cost_cont _ _ _ _ (hg i)).aestronglyMeasurable ?_⟩
    all_goals apply ae_of_all;intro y
    · change ‖(B i y)^2‖≤_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have := hWi i y;dsimp only [W] at this;linarith [ha i y,hg' i y]
    · rw [Real.norm_of_nonneg (ha i y)]
      have := hWi i y;dsimp only [W] at this;linarith [sq_nonneg (B i y),hg' i y]
    · rw [Real.norm_of_nonneg (hg' i y)]
      have := hWi i y;dsimp only [W] at this;linarith [sq_nonneg (B i y),ha i y]
  have hRow (i : O) : Integrable (fun y=>(U i y)^2) law ∧
      (∫ y,(U i y)^2 ∂law)≤3*(∫ y,W i y ∂law) := by
    obtain ⟨bi,hAi,hGi⟩ := hi i
    obtain ⟨h1,h2⟩ := natural_domain C _ c hL hc (f i) (hf i) law hAi
    obtain ⟨h3,h4⟩ := natural_domain D _ b hL hb' (g i) (hg i) law hGi
    have hh := two_row_form_domain μ hb hp hβ e he C D c b hC hD (f i) (g i) (B i)
      (hf i) (hg i) h1 h2 h3 h4 bi (hmB i).aestronglyMeasurable
    refine ⟨hh.1,hh.2.trans_eq ?_⟩
    change _=3*(∫ y,(B i y)^2+A i y+G i y ∂law)
    have hBA : Integrable (fun y=>(B i y)^2+A i y) law := bi.add hAi
    rw [integral_add hBA hGi,integral_add bi hAi]
  let S := fun y=>∑ i,W i y
  have hSi : Integrable S law := integrable_finsetSum _ (fun i _=> ((hi i).1.add (hi i).2.1).add (hi i).2.2)
  have hS : (∫ y,S y ∂law)≤∫ y,H y ∂law := integral_mono hSi hHi hHt
  refine ⟨integrable_finsetSum _ (fun i _=>(hRow i).1),?_⟩
  rw [integral_finsetSum _ (fun i _=>(hRow i).1)]
  apply (sum_le_sum (fun i _=>(hRow i).2)).trans
  rw [←mul_sum,←integral_finsetSum (f:=W) univ (fun i _=>((hi i).1.add (hi i).2.1).add (hi i).2.2)]
  exact mul_le_mul_of_nonneg_left hS (by norm_num)
end
end ColdStartV13.VisitCoefficientStackedBochner
#print axioms ColdStartV13.VisitCoefficientStackedBochner.actual_stack
