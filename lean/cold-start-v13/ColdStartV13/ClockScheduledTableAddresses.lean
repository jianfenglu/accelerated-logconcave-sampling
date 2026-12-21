
import ColdStartV13.VisitProjectionSupport
import ColdStartV13.ComparisonTableTree
import ColdStartV13.Precision
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The actual source midpoint c=1/2 and the Fejer interior nodes. Root time
is inherited unchanged by all their local clock descendants and auxiliary
grid rows. No statement here imposes a floor on a freely chosen initial t. -/
namespace ColdStartV13.ClockScheduledTableAddresses
open Set Finset
open ColdStartV13.Quadrature ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitArithmetic ColdStartV13.VisitProjectionSupport
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
noncomputable section

theorem scaled_interior_floor (n i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
    1/(2*(n:ℝ)^2)  ≤  node n i/2 := by
  have hn : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have h₀ : 0 ≤ (i:ℝ)/n := by positivity
  have h₁ : (i:ℝ)/n ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast hin)
  let u := Real.pi/2*((i:ℝ)/n)
  have hs : (i:ℝ)/n ≤ Real.sin u := Real.le_sin_mul h₀ h₁
  have hsmall : 1/(n:ℝ) ≤ Real.sin u := (div_le_div_of_nonneg_right (by exact_mod_cast hi) hn.le).trans hs
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 1/(n:ℝ)) hsmall 2
  have hangle : angle n i=2*u := by dsimp [angle,u]; ring
  unfold node
  rw [hangle,Real.cos_two_mul']
  convert mul_le_mul_of_nonneg_right hsq (by norm_num : (0:ℝ) ≤ 1/2) using 1 <;> ring_nf
  nlinarith [Real.sin_sq_add_cos_sq u]

theorem root_time_floor (p : ℕ) {i : Clock p} (hi : i ∈ rootIndices p) :
    1/(2*((2^p:ℝ)^2)^2)  ≤  node ((2^p)^2) i/2 := by
  have hmem := (List.mem_filter.mp hi).2
  have hi₀ : i.val≠0 ∧ i.val≠(2^p)^2 := of_decide_eq_true hmem
  have hb : i.val ≤ (2^p)^2 := by have h := i.isLt; omega
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using scaled_interior_floor ((2^p)^2) i (by have := hi₀.1; omega) hb

abbrev Root (p : ℕ) := {i : Clock p // i ∈ rootIndices p}
/-- Every internal block is rooted at a Fejér node; the history names only
physical output edges. The other two labels are its input and its one
freely chosen local clock, alongside every finite three-index grid row. -/
abbrev Prefix (p H : ℕ) := (j : Fin (H-1)) × (Fin j.val → Clock p)
abbrev Discrete (p H : ℕ) := Option (Root p × Option (Prefix p H × Option (Option (Cube p))))

def time (p H : ℕ) (j : Discrete p H) : ℝ :=
  j.elim (1/2) (fun z => node ((2^p)^2) z.1.val/2)

theorem discrete_floor (p H : ℕ) (j : Discrete p H) :
    1/(2*((2^p:ℝ)^2)^2) ≤ time p H j := by
  cases j with
  | none =>
    change 1/(2*((2^p:ℝ)^2)^2) ≤ 1/2
    have h : (1:ℝ)≤(2^p:ℝ)^2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith [sq_nonneg ((2^p:ℝ)^2-1)]
  | some z => exact root_time_floor p z.1.property

theorem address_of_physical {p j : ℕ} {addr : List (Edge p)}
    (h : PhysicalPath p j addr) :
    ∃ r : Root p,∃ hst : List (Clock p),hst.length=j ∧ nodePath r.val hst=addr := by
  induction h with
  | root i hi => exact ⟨⟨i,hi⟩,[],rfl,rfl⟩
  | output parent i ih =>
    obtain ⟨r,l,hl,he⟩ := ih
    exact ⟨r,i::l,by simp [hl],by simp [nodePath,he]⟩

theorem scheduled_internal_covered {p H j : ℕ} {addr : List (Edge p)}
    (h : PhysicalPath p j addr) (hj : j<H-1) (mark : Option (Option (Cube p))) :
    ∃ r : Root p,∃ a : Prefix p H,
      nodePath r.val (List.ofFn a.2)=addr ∧
      time p H (some (r,some (a,mark)))=node ((2^p)^2) r.val/2 := by
  obtain ⟨r,l,hl,he⟩ := address_of_physical h
  let d : Fin (H-1) := ⟨l.length,hl ▸ hj⟩
  refine ⟨r,⟨d,l.get⟩,?_,rfl⟩
  simpa only [List.ofFn_get] using he

theorem card_discrete (p H : ℕ) :
    Fintype.card (Option (Discrete p H)) ≤
      2 + ((2^p)^2+1)*(1+(H-1)*(((2^p)^2+1)^(H-1))*
        (2+(((2^p)^2+1)*(2^p+1)*(2^p+1)))) := by
  classical
  let b := (2^p)^2+1
  have hb : 1≤b := by dsimp [b];omega
  have hR : Fintype.card (Root p)≤b := by
    simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun i : Clock p => i ∈ rootIndices p)
  have hP : Fintype.card (Prefix p H)≤(H-1)*b^(H-1) := by
    change Fintype.card ((i : Fin (H-1)) × (Fin i.val→Clock p))≤_
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _i : Fin (H-1), b^(H-1) := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [Fintype.card_fun,Fintype.card_fin] using
          Nat.pow_le_pow_right hb (show i.val≤H-1 by have h:=i.isLt;omega)
      _ = _ := by simp
  have hB : Fintype.card (Cube p)=b*(2^p+1)*(2^p+1) := by simp [VisitGrid.Cube,VisitGrid.Clock,VisitGrid.Axis,b,mul_assoc]
  change Fintype.card (Option (Option (Root p × Option (Prefix p H × Option (Option (Cube p))))))≤_
  simp only [Fintype.card_option,Fintype.card_prod,hB]
  let g := b*(2^p+1)*(2^p+1)
  change Fintype.card (Root p)*(Fintype.card (Prefix p H)*(g+1+1)+1)+1+1 ≤ _
  calc
    _ ≤ b*((H-1)*b^(H-1)*(g+1+1)+1)+1+1 := by
      exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul hR (Nat.add_le_add_right (Nat.mul_le_mul_right (g+1+1) hP) 1)) 1) 1
    _ = _ := by dsimp [g,b]; ring

theorem scheduled_count_and_floor {A K s : ℕ} (hA : 1≤A) (hK : 16≤K) (hdy : K=2^s) :
    let p := s*A
    let n := Precision.n A K
    let k := K/2
    Fintype.card (Option (Discrete p k)) ≤ 4*(n^K)^4 ∧
      (∀ j : Discrete p k,1/(2*(n:ℝ)) ≤ time p k j) := by
  intro p n k
  let m := 2^p
  let β := (m^2+1)
  have hm : 2≤m := by
    have hs : 1≤s := by by_contra! hh; interval_cases s; simp_all
    exact Nat.le_self_pow (Nat.mul_pos hs hA).ne' 2
  have hn : n=m^4 := by
    dsimp [n,m,p,Precision.n]
    rw [Precision.M₀_dyadic hdy]
  have hm2 : 2≤m^2 := hm.trans (Nat.le_self_pow (by decide) m)
  have hβ : β≤n := by dsimp [β]; rw [hn]; nlinarith only [hm2,Nat.mul_le_mul_right (m^2) hm2]
  have hmn : m+1≤n := (Nat.add_le_add_right (Nat.le_self_pow (by decide : 2≠0) m) 1).trans hβ
  have hkN : K≤n := calc
    K = 2^s := hdy
    _ ≤ 2^(s*A) := Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right s hA)
    _ ≤ n := by rw [hn]; exact Nat.le_self_pow (by decide) m
  have hn0 : 1≤n := by omega
  let P := n^K
  have hN : n≤P := Nat.le_self_pow (by omega) _
  have hk : k-1≤K := (Nat.sub_le _ _).trans (Nat.div_le_self _ _)
  have hbr : β^(k-1)≤P := (Nat.pow_le_pow_left hβ _).trans (Nat.pow_le_pow_right hn0 hk)
  have hc : 2+β*(m+1)*(m+1) ≤ P := by
    have hn2 : 2≤n := by omega
    have hp4 : n^4≤P := Nat.pow_le_pow_right hn0 (by omega)
    have hprod := Nat.mul_le_mul (Nat.mul_le_mul hβ hmn) hmn
    apply le_trans _ hp4
    nlinarith only [hprod,hn2,Nat.mul_le_mul_right (n*n*n) hn2]
  have hh : (k-1)*β^(k-1) ≤ P*P := Nat.mul_le_mul (hk.trans (hkN.trans hN)) hbr
  have hP : 2≤P := by omega
  constructor
  · have h := card_discrete p k
    change Fintype.card (Option (Discrete p k))≤2+β*(1+(k-1)*β^(k-1)*(2+β*(m+1)*(m+1))) at h
    apply h.trans
    have hbig := Nat.mul_le_mul (hβ.trans hN) (Nat.add_le_add_left (Nat.mul_le_mul hh hc) 1)
    change 2+β*(1+(k-1)*β^(k-1)*(2+β*(m+1)*(m+1))) ≤ 4*P^4
    nlinarith only [hbig,hP,Nat.le_self_pow (by decide : 4≠0) P]
  · intro j
    have hj := discrete_floor p k j
    have hnr : (n:ℝ)=((2:ℝ)^p)^4 := by exact_mod_cast hn
    rw [hnr]
    convert hj using 1; ring

end
end ColdStartV13.ClockScheduledTableAddresses
