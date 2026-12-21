import ColdStartV13.VisitMeanForcePhysicalImpulse
import ColdStartV13.ClockScheduledTableAddresses
import ColdStartV13.InitialBlockCoordinates
import Mathlib.Algebra.BigOperators.Ring.List

namespace ColdStartV13.VisitMeanForcePhysicalFrontier
open ColdStartV13.VisitMeanForcePhysicalImpulse
open ColdStartV13.ComparisonTableRead ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitProjectionWeights
open ColdStartV13.Quadrature ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.InitialBlockCoordinates
open scoped BigOperators
noncomputable section

private theorem local_mass {p : ℕ} (hp : 1≤p) :
    ((localWeights p).map Prod.snd).sum=1 := by
  unfold localWeights
  simp only [List.map_map,Function.comp_def]
  rw [←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  have h : (∑i : Clock p,outputWeight p i)=
      ∑ i ∈ Finset.range ((2^p)^2+1),clenshawCurtis (gridN p) i :=
    Fin.sum_univ_eq_sum_range (fun i=>clenshawCurtis (gridN p) i) _
  rw [h,←order_gridN p hp]
  exact weight_mass_one _ _

private theorem root_mass {p : ℕ} (hp : 1≤p) :
    ((rootNodes p).map Prod.snd).sum=1 := by
  classical
  have hn : (rootIndices p).Nodup := (List.nodup_finRange _).filter _
  unfold rootNodes
  simp only [List.map_map,Function.comp_def]
  rw [←List.sum_toFinset _ hn]
  calc
    _ = ∑ i : Clock p,fejer (gridN p) i := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      by_cases h0 : i.val=0
      · rw [show (i:ℕ)=0 from h0]
        exact (fejer_endpoint_zero (gridN p)).1
      by_cases hT : i.val=(2^p)^2
      · rw [show (i:ℕ)=order (gridN p) by rw [order_gridN p hp];exact hT]
        exact (fejer_endpoint_zero (gridN p)).2
      · exfalso
        apply hi
        have h0i : i ≠ 0 := by
          intro h
          apply h0
          simp [h]
        simp [rootIndices,h0i,hT]
    _ = 1 := fejer_clock_mass hp

private theorem step_mass {p : ℕ} (hp : 1≤p) (xs : List (TypedWeighted p)) :
    ((nextNodes p xs).map Prod.snd).sum=(xs.map Prod.snd).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold nextNodes at ih ⊢
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_map,
      Function.comp_def,List.map_cons,List.sum_cons,ih]
    have h : ((localWeights p).map (fun j : Clock p×ℝ=>x.2*j.2)).sum=x.2 := by
      rw [List.sum_map_mul_left,local_mass hp,mul_one]
    rw [h]

theorem mass {p n : ℕ} (hp : 1≤p) : ∑i : Index p n,VisitMeanForcePhysicalImpulse.weight i=1 := by
  rw [←List.sum_ofFn]
  change (List.ofFn (fun i : Index p n=>((ComparisonTableRead.frontier p n).get i).2)).sum=1
  have hList :
      (List.ofFn (fun i : Index p n=>((ComparisonTableRead.frontier p n).get i).2)).sum =
        ((ComparisonTableRead.frontier p n).map Prod.snd).sum :=
    congrArg List.sum (List.ofFn_getElem_eq_map (ComparisonTableRead.frontier p n)
      (fun a : TypedWeighted p=>a.2))
  rw [hList]
  clear hList
  induction n with
  | zero => exact root_mass hp
  | succ n ih => rw [ComparisonTableRead.frontier,step_mass hp,ih]

private theorem nonneg_on {p n : ℕ} {x : TypedWeighted p} (hx : x ∈ ComparisonTableRead.frontier p n) :
    0≤x.2 := by
  induction n generalizing x with
  | zero =>
    unfold ComparisonTableRead.frontier rootNodes at hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact (fejer_bounds _ _).1
  | succ n ih =>
    unfold ComparisonTableRead.frontier nextNodes at hx
    obtain ⟨y,hy,h⟩ := List.mem_flatMap.mp hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    unfold localWeights at hj
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hj
    exact mul_nonneg (ih hy) (clenshawCurtis_bounds _ _).1.le

theorem weight_nonneg {p n : ℕ} (i : Index p n) : 0≤VisitMeanForcePhysicalImpulse.weight i :=
  nonneg_on (List.get_mem _ _)

theorem radius_open {p n : ℕ} {q : ℝ} (hq : 0<q) (hQ : q^2≤1/2) (i : Index p n) :
    0<leafRadius q i ∧ leafRadius q i<1 := by
  let x := entry i
  have hx : x∈ComparisonTableRead.frontier p n := List.get_mem _ _
  obtain ⟨y,hy,he⟩ := frontier_ancestor hx (k:=0) (Nat.zero_le n)
  have hroot : x.1.1∈rootIndices p := by
    have hr := congrArg (fun u : Clock p×List (Clock p)=>u.1) he
    change y.1.1=x.1.1 at hr
    rw [←hr]
    unfold ComparisonTableRead.frontier rootNodes at hy
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
    exact hj
  have ht : 0<node ((2^p)^2) x.1.1/2 :=
    (by positivity : 0 < 1/(2*((2^p:ℝ)^2)^2)).trans_le (root_time_floor p hroot)
  have hu := ColdStartV13.QuadratureError.node_mem_unitInterval ((2^p)^2) x.1.1
  have hv : 0≤1-(node ((2^p)^2) x.1.1/2)^2 := by
    nlinarith only [hu.1,hu.2,mul_nonneg hu.1 (sub_nonneg.mpr hu.2)]
  have hR : rootRadius p x.1.1<1 := by
    unfold rootRadius
    have h₀ : 1-(node ((2^p)^2) x.1.1/2)^2<1 := sub_lt_self _ (sq_pos_of_pos ht)
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hv h₀
  change 0<radius q x.1.1 x.1.2 ∧ radius q x.1.1 x.1.2<1
  refine ⟨(radius_bounds hq hQ _ _).1,?_⟩
  unfold radius
  exact (mul_le_of_le_one_right (rootRadius_bounds p x.1.1).1.le
    (pow_le_one₀ (sq_nonneg q) (hQ.trans (by norm_num)))).trans_lt hR

#print axioms mass
#print axioms weight_nonneg
#print axioms radius_open
end
end ColdStartV13.VisitMeanForcePhysicalFrontier
