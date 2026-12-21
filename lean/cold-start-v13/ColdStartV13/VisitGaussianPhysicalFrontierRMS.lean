import ColdStartV13.ComparisonTableRead
import ColdStartV13.VisitGaussianZeroMismatch

namespace ColdStartV13.VisitGaussianPhysicalFrontierRMS
open ColdStartV13.ComparisonTableRead ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitProjectionWeights ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.Quadrature
open ColdStartV13.VisitGaussianInitialMismatch (rms mem_linear linear_error)
open Finset MeasureTheory
noncomputable section

private theorem sum_filtered {A : Type*} (l : List A) (f : A→ℝ) (q : A→Bool)
    (h : ∀a∈l, q a=false→f a=0) :
    ((l.filter q).map f).sum=(l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have ht := ih (fun x hx=>h x (List.mem_cons_of_mem _ hx))
    by_cases ha:q a=true
    · simp [ha,ht]
    · have hf := h a (List.mem_cons_self ..) (Bool.eq_false_of_not_eq_true ha)
      simp [ha,ht,hf]

private theorem mass_root (p : ℕ) (hp : 1≤p) :
    ((rootNodes p).map Prod.snd).sum=1 := by
  have h0 := fejer_endpoint_zero (gridN p)
  have hOrd : order (gridN p)=(2^p)^2 := order_gridN p hp
  unfold rootNodes rootIndices
  simp only [List.map_map,Function.comp_def]
  rw [sum_filtered]
  · rw [←Fin.sum_univ_def]
    change (∑ i : Clock p, fejer (gridN p) i.val)=1
    rw [Fin.sum_univ_eq_sum_range]
    simpa only [←hOrd,fejer] using weight_mass_one (gridN p) ((order (gridN p):ℝ)-1)
  · intro i _ hi
    have hn : ¬(i.val≠0 ∧ i.val≠(2^p)^2) := of_decide_eq_false hi
    change fejer (gridN p) i.val=0
    by_cases h : i.val=0
    · rw [h]
      exact h0.1
    · have he : i.val=(2^p)^2 := by by_contra he;exact hn ⟨h,he⟩
      rw [he,←hOrd]
      exact h0.2

private theorem mass_local (p : ℕ) (hp : 1≤p) :
    ((localWeights p).map Prod.snd).sum=1 := by
  have hOrd : order (gridN p)=(2^p)^2 := order_gridN p hp
  simp only [localWeights,List.map_map,Function.comp_def]
  rw [←Fin.sum_univ_def]
  change (∑ i : Clock p, clenshawCurtis (gridN p) i.val)=1
  rw [Fin.sum_univ_eq_sum_range]
  simpa only [←hOrd,clenshawCurtis] using
    weight_mass_one (gridN p) ((order (gridN p):ℝ)^2-1)

private theorem sum_scale {A : Type*} (s : List A) (w : A→ℝ) (a : ℝ) :
    (s.map (fun i=>a*w i)).sum=a*(s.map w).sum := by
  induction s with
  | nil => simp
  | cons i s ih => simp only [List.map_cons,List.sum_cons,ih,mul_add]

private theorem next_mass (p : ℕ) (hp : 1≤p) (s : List (TypedWeighted p)) :
    ((nextNodes p s).map Prod.snd).sum=(s.map Prod.snd).sum := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    have hNext : nextNodes p (i::s)=
        (localWeights p).map (fun j=>((i.1.1,j.1::i.1.2),i.2*j.2)) ++ nextNodes p s := rfl
    rw [hNext,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons,List.map_map]
    change ((localWeights p).map (fun j=>i.2*j.2)).sum+(s.map Prod.snd).sum=
      i.2+(s.map Prod.snd).sum
    rw [sum_scale,mass_local p hp,mul_one]

theorem mass (p n : ℕ) (hp : 1≤p) : ((frontier p n).map Prod.snd).sum=1 := by
  induction n with
  | zero => exact mass_root p hp
  | succ n ih =>
    change ((nextNodes p (ComparisonTableRead.frontier p n)).map Prod.snd).sum=1
    rw [next_mass p hp,ih]

theorem nonneg {p n : ℕ} {j : TypedWeighted p} (hj : j∈frontier p n) : 0≤j.2 := by
  induction n generalizing j with
  | zero =>
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp hj
    exact (fejer_bounds (gridN p) i).1
  | succ n ih =>
    obtain ⟨r,hr,hej⟩:=List.mem_flatMap.mp hj
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hej
    obtain ⟨k,_,rfl⟩:=List.mem_map.mp hi
    exact mul_nonneg (ih hr) ((clenshawCurtis_bounds (gridN p) k).1.le)

private theorem weighted_sub {A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : List A) (w : A→ℝ) (a b : A→E) :
    (l.map (fun j=>w j • a j)).sum-(l.map (fun j=>w j • b j)).sum=
      (l.map (fun j=>w j • (a j-b j))).sum := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons,List.sum_cons,smul_sub]
    have h : (l.map (fun j=>w j • a j)).sum-(l.map (fun j=>w j • b j)).sum=
        (l.map (fun j=>w j • a j-w j • b j)).sum := by simpa only [smul_sub] using ih
    rw [←h]
    abel

/-- Final weighted join on the literal physical terminal labels of
the individual traversal. Every Fejér times Clenshaw--Curtis weight
is nonnegative and the total is exactly one. No dimension, number of
leaves, or auxiliary-reference count multiplies the leaf RMS. -/
theorem leaf (p n : ℕ) (hp : 1≤p) {Ω E : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (actual compare : (Clock p×List (Clock p))→Ω→E) {e : ℝ}
    (h : ∀ j∈frontier p n,
      MemLp (fun u=>actual j.1 u-compare j.1 u) 2 μ ∧
      rms μ (fun u=>actual j.1 u-compare j.1 u)≤e) :
    let error := fun u => ((frontier p n).map (fun j=>j.2 • actual j.1 u)).sum-
      ((frontier p n).map (fun j=>j.2 • compare j.1 u)).sum
    MemLp error 2 μ ∧ rms μ error≤e := by
  intro error
  let l := frontier p n
  let I := Fin l.length
  let w : I→ℝ := fun j=>(l.get j).2
  let f : I→Ω→E := fun j u=> actual (l.get j).1 u-compare (l.get j).1 u
  have hf (j:I):MemLp (f j) 2 μ∧rms μ (f j)≤e := h _ (List.get_mem _ _)
  have heq (u:Ω) : error u=(fun _ : Ω=> (0:E)) u+∑j,w j • f j u := by
    change (l.map (fun j=>j.2 • actual j.1 u)).sum-(l.map (fun j=>j.2 • compare j.1 u)).sum=
      (0:E)+∑ j,w j • f j u
    rw [zero_add,Fin.sum_univ_def]
    simp only [List.finRange,List.map_ofFn,Function.comp_def,w,f,List.get_eq_getElem]
    exact (weighted_sub l Prod.snd (fun j=>actual j.1 u) (fun j=>compare j.1 u)).trans
      (congrArg List.sum (List.ofFn_getElem_eq_map l
        (fun j : TypedWeighted p=>j.2 • (actual j.1 u-compare j.1 u))).symm)
  have h0:MemLp (fun _ : Ω=>(0:E)) 2 μ := MemLp.zero'
  have hE := mem_linear μ w f _ error (fun j=>(hf j).1) h0 heq
  have hN (j : I) : 0≤w j := nonneg (List.get_mem _ _)
  have hM : (∑j,w j)=1 := by
    change (∑ j : Fin l.length,(l.get j).2)=1
    rw [Fin.sum_univ_def]
    simp only [List.finRange,List.map_ofFn,Function.comp_def,List.get_eq_getElem]
    exact (congrArg List.sum (List.ofFn_getElem_eq_map l (Prod.snd : TypedWeighted p→ℝ))).trans
      (mass p n hp)
  refine ⟨hE,(linear_error μ w f (fun j=>(hf j).1) _ error h0 hE heq).trans ?_⟩
  have hZero : rms μ (fun _ : Ω=>(0:E))=0 := lpNorm_fun_zero 2 μ
  rw [hZero,zero_add]
  calc
    _≤ ∑j,w j*e := sum_le_sum (fun j _=>by
      rw [abs_of_nonneg (hN j)]
      exact mul_le_mul_of_nonneg_left (hf j).2 (hN j))
    _=e := by rw [←sum_mul,hM,one_mul]
end
end ColdStartV13.VisitGaussianPhysicalFrontierRMS
#print axioms ColdStartV13.VisitGaussianPhysicalFrontierRMS.mass
#print axioms ColdStartV13.VisitGaussianPhysicalFrontierRMS.leaf
