import ColdStartV13.VisitGaussianCreatorBlockScale
import ColdStartV13.ComparisonTableBounds
import ColdStartV13.VisitScheduledAccuracy

namespace ColdStartV13.VisitGaussianCreatorCoefficientBudget
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitScales
open ColdStartV13.VisitStorageBridge ColdStartV13.VisitValidity ColdStartV13.VisitCoefficients
open ColdStartV13.VisitGaussianNativeCreatorStamp ColdStartV13.VisitGaussianCreatorBlockScale
open ColdStartV13.ComparisonTableBounds ColdStartV13.Precision
open ColdStartV13.ComparisonTableTree
noncomputable section

def B (q : ℝ) : ℝ := 112/q^4

def price {p d : ℕ} (q : ℝ) (s : State p d) (r : Stored p d) : Prop :=
  ∀ a∈r.refs, |a.2|≤B q*tableScale s a.1.1

structure Invariant {p d : ℕ} (q : ℝ) (s : State p d) : Prop where
  current : price q s s.cfg.row
  stored : ∀ a r,s.cfg.scope.getRow a=some r → price q s r

theorem root_price {p d : ℕ} {q : ℝ} (hq : 0<q) (hq' : q≤1/2) (hp : 1≤p)
    (X Z : Vec d) (t : Task) (i j : Clock p) :
    price q (VisitGaussianNativeCreatorStamp.root t X Z i) (initialStored X Z j) := by
  intro a ha
  obtain ⟨k,_,rfl⟩:=List.mem_map.mp ha
  change |rootMatrix p j k|≤B q*1
  rw [mul_one]
  refine (rootMatrix_entry_bound hp j k).trans ?_
  unfold B
  exact (le_div_iff₀ (by positivity : 0<q^4)).2 (by
    linarith [pow_le_one₀ (n:=4) hq.le (show q≤1 by linarith)])

theorem original_local {A K u d k : ℕ}
    (P : Parameters A K u 112) (hA : 18≤A) (cfg : Config (u*A) d)
    (h : ReadyRow (Precision.q A K) (bits A K u) k cfg.scope cfg.row)
    (i j : Cube (u*A)) :
    let q:=Precision.q A K
    |coefficient (u*A) cfg.row.radius cfg.row.speed (R q (τ cfg.row)) (bits A K u) i j|
      ≤ B q*τ cfg.row := by
  intro q
  let ρ:=R q (τ cfg.row)
  let L : ℝ:=bits A K u
  obtain ⟨hq,hq'⟩:=P.q_range
  obtain ⟨hr,hr₁,hδ,hc,_⟩:=h.shape.bounds hq hq'
  have ht : 0<τ cfg.row := mul_pos hr (by linarith)
  have hρ : q^2≤ρ:=R_lower _ _
  have hρ' : ρ≤1/2:=(one_step hq hq' ht hc).2.1
  have hL : 2≤L := by
    have hK : (16:ℝ)≤K := by exact_mod_cast P.large
    nlinarith [P.bits_sq]
  obtain ⟨hα,hM⟩:=VisitCoefficients.scheduled_precision P hA hρ hρ'
  have h0 := (abs_coordinate_le_row _ j).trans
    (coefficient_bound hr.le hr₁ hδ (R_pos hq _) hρ' hL hα hM i)
  refine h0.trans ?_
  change 112*τ cfg.row/(ρ^2*L)≤B q*τ cfg.row
  have hden : q^4≤ρ^2*L := by
    calc
      _ = (q^2)^2 := by ring
      _ ≤ ρ^2 := pow_le_pow_left₀ (by positivity) hρ 2
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith)
  exact (div_le_div_of_nonneg_left (by positivity) (pow_pos hq _) hden).trans_eq
    (by unfold B; ring)

theorem extended {p d : ℕ} {q L : ℝ} {s : State p d} (h : Invariant q s)
    (good : Good s.cfg) (hq : 0<q) (hρ : R q (τ s.cfg.row)≤1/2)
    (S G : Vec d) (i : Clock p) (j : Cube p) (r : Stored p d)
    (href : r.refs=(gridRows q L s.cfg S G j).refs)
    (hPrice : ∀v,|coefficient p s.cfg.row.radius s.cfg.row.speed (R q (τ s.cfg.row)) L j v|
      ≤B q*τ s.cfg.row) :
    price q (output q L s S G i) r := by
  intro a ha
  rw [href] at ha
  simp only [gridRows,List.mem_append,List.mem_map] at ha
  rcases ha with ⟨aw,hw,rfl⟩ | ⟨v,_,rfl⟩
  · let ρ:=R q (τ s.cfg.row)
    let ξ:=tAt p ρ j/VisitShift.endpoint ρ
    have hEnd : 0<VisitShift.endpoint ρ := Real.sqrt_pos.2
      (by nlinarith [show 0<ρ from R_pos hq _])
    have ht := time_bounds p ρ
      (QuadratureError.node_mem_unitInterval (2^p) j.2.1).1
      (QuadratureError.node_mem_unitInterval (2^p) j.2.1).2
    have hξ₀ : 0≤ξ := div_nonneg ht.1 hEnd.le
    have hξ₁ : ξ≤1 := (div_le_one hEnd).mpr ht.2
    change |(1-ξ)*aw.2|≤B q*tableScale (output q L s S G i) aw.1.1
    rw [stamp_old _ _ _ _ _ _ (Scope.getRow_inside (good.1.1 aw hw)),
      abs_mul,abs_of_nonneg (sub_nonneg.mpr hξ₁)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (h.current aw hw)
  · rw [stamp_new]
    exact hPrice v

/-- Only the number of original stored addresses enters this bound.
A nonzero retained coefficient is no larger than q⁻² times the
current scale, after applying the actual origin stamp guard. -/
theorem l1 {p d : ℕ} {q : ℝ} {s : State p d}
    (hq : 0<q) (good : Good s.cfg)
    (hs : VisitGaussianCreatorBlockScale.Invariant q s)
    (hc : Invariant q s) :
    let l:=activeRefs s.cfg.row
    ∑ i : Fin l.length, |(l.get i).2| ≤
      ((l.length:ℝ)*(112/q^6))*τ s.cfg.row := by
  intro l
  have hcoe (i : Fin l.length) : |(l.get i).2|≤(112/q^6)*τ s.cfg.row := by
    let a:=l.get i
    have hm : a∈activeRefs s.cfg.row := List.get_mem l i
    have hA : a∈s.cfg.row.refs ∧ a.2≠0 := by simpa only [activeRefs,List.mem_filter,decide_eq_true_eq] using hm
    have hLook := good.1.1 a hA.1
    cases hl : s.cfg.scope.getRow a.1 with
    | none => simp [hl] at hLook
    | some r =>
      have ht := (hs.stored a.1 r hl).1
      have hscale := hs.current a hA.1 hA.2
      have hlow : tableScale s a.1.1*q^2 ≤ τ s.cfg.row :=
        (mul_le_mul_of_nonneg_left (R_lower q _) ht.le).trans hscale
      have hu := (le_div_iff₀ (by positivity : (0:ℝ)<q^2)).2 hlow
      calc
        _ ≤ B q*tableScale s a.1.1 := hc.current a hA.1
        _ ≤ B q*(τ s.cfg.row/q^2) := mul_le_mul_of_nonneg_left hu (by unfold B;positivity)
        _ = _ := by unfold B;field_simp
  calc
    _ ≤ ∑ _ : Fin l.length,(112/q^6)*τ s.cfg.row :=
      Finset.sum_le_sum (fun i _=>hcoe i)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring

end
end ColdStartV13.VisitGaussianCreatorCoefficientBudget
#print axioms ColdStartV13.VisitGaussianCreatorCoefficientBudget.original_local
#print axioms ColdStartV13.VisitGaussianCreatorCoefficientBudget.extended
#print axioms ColdStartV13.VisitGaussianCreatorCoefficientBudget.l1
