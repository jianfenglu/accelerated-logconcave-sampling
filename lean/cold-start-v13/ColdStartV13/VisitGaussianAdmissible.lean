import ColdStartV13.VisitGaussianSplitRule
namespace ColdStartV13.VisitGaussianAdmissible
open Finset Set MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth ColdStartV13.VisitAllGaussianEnergy
open ColdStartV13.VisitGaussianLeibniz ColdStartV13.VisitGaussianCutAction ColdStartV13.VisitGaussianSplitRule
open private ColdStartV13.GaussianSobolevGrowth.scaledDerivatives_smooth ColdStartV13.GaussianSobolevGrowth.partial_smooth ColdStartV13.GaussianSobolevGrowth.partial_add ColdStartV13.GaussianSobolevGrowth.growth_finset_sum from ColdStartV13.GaussianSobolevGrowth
open private ColdStartV13.GaussianSobolev.partial_coord from ColdStartV13.GaussianSobolev
open private ColdStartV13.VisitGaussianSplitRule.append_sd from ColdStartV13.VisitGaussianSplitRule
open scoped ContDiff
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι

structure Good (f:E→ℝ):Prop where
  smooth:ContDiff ℝ ∞ f
  grow:∀ I:List ι,PolyGrowth (scaledDerivatives 1 I f)

theorem Good.zeroOrder {f:E→ℝ} (hf:Good f):PolyGrowth f:=hf.grow []
theorem good_const (c:ℝ):Good (fun _:E=>c):=by
  refine ⟨contDiff_const,fun I=>?_⟩
  have H (J:List ι):∃ a:ℝ,scaledDerivatives 1 J (fun _:E=>c)=fun _=>a:=by
    induction J with
    | nil=>exact ⟨c,rfl⟩
    | cons i J ih=>
      obtain ⟨a,h⟩:=ih;refine ⟨0,?_⟩
      funext z
      change 1*partialD i (scaledDerivatives 1 J (fun _:E=>c)) z=0
      rw [h];simp [partialD]
  obtain ⟨a,h⟩:=H I
  rw [h];exact growth_const a

theorem Good.partial {f:E→ℝ} (hf:Good f) (i:ι):Good (partialD i f):=by
  refine ⟨ColdStartV13.GaussianSobolevGrowth.partial_smooth hf.smooth i,fun I=>?_⟩
  have H:scaledDerivatives 1 [i] f=partialD i f:=by funext x;simp [scaledDerivatives]
  rw [←H,←ColdStartV13.VisitGaussianSplitRule.append_sd]
  exact hf.grow _

theorem Good.plus {f g:E→ℝ} (hf:Good f) (hg:Good g):Good (fun z=>f z+g z):=by
  refine ⟨hf.smooth.add hg.smooth,fun I=>?_⟩
  have H (J:List ι):scaledDerivatives 1 J (fun z=>f z+g z)=fun z=>scaledDerivatives 1 J f z+scaledDerivatives 1 J g z:=by
    induction J with
    | nil=>rfl
    | cons i J ih=>
      funext z
      change 1*partialD i (scaledDerivatives 1 J _) z=_
      rw [ih]
      change 1*partialD i (scaledDerivatives 1 J f+scaledDerivatives 1 J g) z=_
      rw [ColdStartV13.GaussianSobolevGrowth.partial_add i z
        ((ColdStartV13.GaussianSobolevGrowth.scaledDerivatives_smooth 1 J hf.smooth).differentiable (by simp) z)
        ((ColdStartV13.GaussianSobolevGrowth.scaledDerivatives_smooth 1 J hg.smooth).differentiable (by simp) z)]
      simp [scaledDerivatives]
  rw [H];exact (hf.grow I).add (hg.grow I)
theorem Good.times {f g:E→ℝ} (hf:Good f) (hg:Good g):Good (fun z=>f z*g z):=by
  refine ⟨hf.smooth.mul hg.smooth,fun I=>?_⟩
  have H:=mul_cuts 1 f g hf.smooth hg.smooth I.get
  rw [List.ofFn_get] at H
  rw [H]
  exact ColdStartV13.GaussianSobolevGrowth.growth_finset_sum univ _ (fun b _=>(hf.grow _).mul (hg.grow _))
theorem Good.negate {f:E→ℝ} (hf:Good f):Good (fun z=>-f z):=by simpa only [neg_one_mul] using (good_const (-1)).times hf
theorem Good.minus {f g:E→ℝ} (hf:Good f) (hg:Good g):Good (fun z=>f z-g z):=by simpa only [sub_eq_add_neg] using hf.plus hg.negate
theorem Good.finSum {α:Type*} (s:Finset α) (F:α→E→ℝ) (hF:∀ i∈s,Good (F i)):Good (fun z=>∑ i∈s,F i z):=by
  classical
  induction s using Finset.induction with
  | empty=>simpa using (good_const (ι:=ι) 0)
  | insert i s hi ih=>
    simp only [sum_insert hi]
    exact (hF i (mem_insert_self i s)).plus (ih (fun j hj=>hF _ (mem_insert_of_mem hj)))
theorem Good.scaleDer {f:E→ℝ} (hf:Good f) (ρ:ℝ) (I:List ι):Good (scaledDerivatives ρ I f):=by
  induction I with
  | nil=>exact hf
  | cons i I ih=>exact (good_const ρ).times (ih.partial i)
theorem Good.growthTwo {f:E→ℝ} (hf:Good f):GrowthTwo f:=
  ⟨hf.zeroOrder,fun i=>(hf.partial i).zeroOrder,fun i j=>((hf.partial j).partial i).zeroOrder⟩
theorem Good.memSq {f:E→ℝ} (hf:Good f):MemLp f 2 (gaussian ι):=hf.zeroOrder.memLp_two hf.smooth.continuous.measurable

theorem good_coordinate (i:ι):Good (fun z:E=>z i):=by
  refine ⟨(EuclideanSpace.proj i:E→L[ℝ]ℝ).contDiff,fun I=>?_⟩
  induction I using List.reverseRecOn with
  | nil=>exact growth_coord i
  | append_singleton J k _=>
    rw [ColdStartV13.VisitGaussianSplitRule.append_sd]
    have H:scaledDerivatives 1 [k] (fun z:E=>z i)= fun _=>if i=k then 1 else 0:=by
      funext z
      simp only [scaledDerivatives,one_mul]
      simpa only [eq_comm] using ColdStartV13.GaussianSobolev.partial_coord k i z
    rw [H]
    exact (good_const _).grow J

theorem Good.div {U:ι→E→ℝ} (h:∀ i,Good (U i)) (ρ:ℝ):Good (fun z=>ρ*divergence U z):=by
  apply (good_const ρ).times
  exact Good.finSum univ _ (fun i _=>((good_coordinate i).times (h i)).minus ((h i).partial i))
theorem Good.contraction {α β:Type} [Fintype α] {T:α→β→E→ℝ} {V₀:α→E→ℝ}
    (hT:∀ i j,Good (T i j)) (hV:∀ i,Good (V₀ i)) (j:β):Good (act T V₀ j):=
  Good.finSum univ _ (fun i _=>(hT i j).times (hV i))
end
end ColdStartV13.VisitGaussianAdmissible
#print axioms ColdStartV13.VisitGaussianAdmissible.Good.div
#print axioms ColdStartV13.VisitGaussianAdmissible.Good.contraction
