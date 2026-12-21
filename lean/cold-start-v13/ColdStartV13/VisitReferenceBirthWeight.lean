import ColdStartV13.VisitErrorWeights
import ColdStartV13.VisitAuxiliaryContraction
import ColdStartV13.VisitWeightedMaximum
import ColdStartV13.VisitRecursiveGaussian

/-! The source reference-weight argument on the literal stored
controller. A nonzero old column keeps its birth scale when a grid
row is retained. An output copy erases all old column coefficients. -/
namespace ColdStartV13.VisitReferenceBirthWeight

open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitScales
open ColdStartV13.VisitShift ColdStartV13.VisitStorageBridge
open ColdStartV13.VisitCoefficients ColdStartV13.VisitAuxiliaryContraction
open ColdStartV13.VisitErrorWeights ColdStartV13.VisitWeightedMaximum
open ColdStartV13.VisitRecursiveGaussian ColdStartV13.VisitDistinctReferences
open scoped BigOperators

noncomputable section

variable {p d : ℕ}

def tau (r : Stored p d) : ℝ := r.radius*r.speed

def Origin (q : ℝ) (scope : Scope p d) (row : Stored p d) : Prop :=
  ∀ aw ∈ row.refs, aw.2≠0 →
    ∃ target, scope.getRow aw.1=some target ∧
      ∃ t, 0<t ∧ t≤cap q ∧ U q t≤tau row ∧ 0≤tau target ∧ tau target≤V q t

structure OriginConfig (q : ℝ) (cfg : Config p d) : Prop where
  current : Origin q cfg.scope cfg.row
  stored : ∀ a row, cfg.scope.getRow a=some row → Origin q cfg.scope row

private theorem initial_tau_bounds (X Z : Vec d) (i : Clock p) :
    1/4≤tau (initialStored X Z i) ∧ tau (initialStored X Z i)≤1/2 := by
  obtain ⟨hv,hv1⟩ := QuadratureError.node_mem_unitInterval ((2^p)^2) i
  have hx : ((Quadrature.node ((2^p)^2) i)/2)^2≤1/4 := by nlinarith
  have hR : (1:ℝ)/2≤√(1-(Quadrature.node ((2^p)^2) i/2)^2) :=
    (Real.le_sqrt (by norm_num) (by linarith)).2 (by linarith)
  have hR1 : √(1-(Quadrature.node ((2^p)^2) i/2)^2)≤1 :=
    Real.sqrt_le_one.mpr (by nlinarith)
  change 1/4≤√(1-(Quadrature.node ((2^p)^2) i/2)^2)*(1/2) ∧
    √(1-(Quadrature.node ((2^p)^2) i/2)^2)*(1/2)≤1/2
  constructor <;> linarith

private theorem initial_origin {q : ℝ} (hq : 0<q) (hq2 : q≤1/2)
    (X Z : Vec d) (i : Clock p) : Origin q (initialScope X Z) (initialStored X Z i) := by
  intro aw haw _
  unfold initialStored at haw
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp haw
  let t := tau (initialStored X Z i)
  obtain ⟨ht0,ht1⟩ := initial_tau_bounds X Z i
  obtain ⟨hc0,hc1⟩ := initial_tau_bounds X Z j
  have hpos : 0<t := by change 0<tau (initialStored X Z i); linarith
  have hcap : t≤cap q := ht1.trans ((by norm_num : (1:ℝ)/2≤1).trans (cap_ge_one hq hq2))
  have hStep := one_step hq hq2 hpos hcap
  refine ⟨initialStored X Z j,rfl,t,hpos,hcap,hStep.2.2.2.1,(by linarith),hc1.trans ?_⟩
  have hsmall : t≤1 := ht1.trans (by norm_num)
  unfold V
  rw [R_small q hsmall]
  apply (le_div_iff₀ (by positivity : 0<(2*q^2)^3)).2
  have hpow : (2*q^2)^3≤(1/2:ℝ)^3 :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) _
  exact (mul_le_mul_of_nonneg_left hpow (by norm_num : (0:ℝ)≤1/2)).trans (by
    change 1/2*(1/2:ℝ)^3≤tau (initialStored X Z i)
    linarith)

private theorem initial_origins {q : ℝ} (hq : 0<q) (hq2 : q≤1/2)
    (X Z : Vec d) (task : Task) (i : Clock p) :
    OriginConfig q (initialCfg task X Z i) := by
  refine ⟨initial_origin hq hq2 X Z i,?_⟩
  rintro ⟨k,j⟩ row hj
  cases k with
  | zero =>
    cases j with
    | inl c =>
      have h : row=initialStored X Z c := by
        simpa [initialCfg,initialScope,Scope.getRow] using hj.symm
      rw [h]
      exact initial_origin hq hq2 X Z c
    | inr j => simp [initialCfg,initialScope,Scope.getRow] at hj
  | succ k => simp [initialCfg,initialScope,Scope.getRow] at hj

private theorem append_old_origin {q : ℝ} {scope : Scope p d} {row : Stored p d}
    (h : Origin q scope row) (last : Key p→Option (Stored p d)) :
    Origin q (scope++[last]) row := by
  intro aw haw hne
  obtain ⟨target,hT,ht⟩ := h aw haw hne
  have hi : aw.1.1<scope.length := Scope.getRow_inside (by rw [hT]; rfl)
  exact ⟨target,(Scope.getRow_append_of_inside scope last _ hi).trans hT,ht⟩

private def block (table : Cube p→Stored p d) : Key p→Option (Stored p d) :=
  Sum.elim (fun _ => none) (some ∘ table)

private theorem new_origin {q L : ℝ} (cfg : Config p d) (S G : Vec d) (j : Cube p)
    (hOld : Origin q cfg.scope cfg.row) (row : Stored p d)
    (hT : 0<tau cfg.row) (hCap : tau cfg.row≤cap q)
    (hRefs : row.refs=(gridRows q L cfg S G j).refs)
    (hLower : U q (tau cfg.row)≤tau row)
    (hRetain : 1-tAt p (R q (tau cfg.row)) j/endpoint (R q (tau cfg.row)) ≠ 0 →
      tau cfg.row≤tau row)
    (hNew : ∀ i, tau (gridRows q L cfg S G i)=V q (tau cfg.row))
    (hV : 0≤V q (tau cfg.row)) :
    Origin q (cfg.scope++[block (gridRows q L cfg S G)]) row := by
  intro aw hw hne
  rw [hRefs] at hw
  change aw ∈ (cfg.row.refs.map (fun a =>
    (a.1,(1-tAt p (R q (tau cfg.row)) j/endpoint (R q (tau cfg.row)))*a.2))) ++
    ((allCube p).map (fun i => ((cfg.scope.length,Sum.inr i),
      coefficient p cfg.row.radius cfg.row.speed (R q (tau cfg.row)) L j i))) at hw
  rcases List.mem_append.mp hw with hO|hN
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hO
    have hα : 1-tAt p (R q (tau cfg.row)) j/endpoint (R q (tau cfg.row))≠0 :=
      fun h => hne (by rw [h,zero_mul])
    have ha' : a.2≠0 := fun h => hne (by rw [h,mul_zero])
    obtain ⟨target,hT,σ,hσ,hσcap,hσu,hσpos,hσv⟩ :=
      append_old_origin hOld (block (gridRows q L cfg S G)) a ha ha'
    exact ⟨target,hT,σ,hσ,hσcap,hσu.trans (hRetain hα),hσpos,hσv⟩
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hN
    have hs : Scope.getRow (cfg.scope++[block (gridRows q L cfg S G)])
      (cfg.scope.length,Sum.inr i)=some (gridRows q L cfg S G i) := by
      rw [Scope.getRow_append_index]
      rfl
    exact ⟨_,hs,tau cfg.row,hT,hCap,hLower,(hNew i).symm ▸ hV,(hNew i).le⟩

private theorem output_origins {A K s d n : ℕ} {cfg : Config (s*A) d}
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hcut : A^2≤K)
    (live : Live A K s d n cfg) (S G : Vec d) (i : Clock (s*A))
    (H : OriginConfig (Precision.q A K) cfg) :
    OriginConfig (Precision.q A K)
      (outputCfg cfg (gridRows (Precision.q A K) (Precision.bits A K s) cfg S G) i) := by
  let q := Precision.q A K
  let L : ℝ := Precision.bits A K s
  let t := tau cfg.row
  let R₀ := R q t
  let V₀ := fixed_parameters hA hK hdy hcut
  let table := gridRows q L cfg S G
  let C := outputCfg cfg table i
  obtain ⟨hq,hq2⟩ := V₀.q_range
  obtain ⟨hr,hr1,hδ,hcap,hR,_,hR1,hL⟩ := live_geometry live hA hK hdy hcut
  change 0<R₀ at hR
  change R₀≤1/2 at hR1
  change 2≤L at hL
  have ht : 0<t := by unfold t tau; positivity
  have hStep := one_step hq hq2 ht hcap
  have hNew (j : Cube (s*A)) : tau (table j)=V q t := by
    have hs := (scale_bounds hR hR1 hL j).1
    change (cfg.row.radius*scale (s*A) R₀ L j) *
      (V q t/(cfg.row.radius*scale (s*A) R₀ L j))=V q t
    rw [mul_div_cancel₀ _ (mul_pos hr hs).ne']
  have hCopy : tau C.row=U q t := by
    change (cfg.row.radius*scale (s*A) R₀ L (outIndex i))*cfg.row.speed=U q t
    rw [(out_copy V₀.p_pos i hR hR1 L).1]
    unfold VisitScales.U R₀ t tau
    ring
  have hω : endpoint R₀≠0 := by
    apply (Real.sqrt_pos.mpr _).ne'
    nlinarith
  have hRetain : 1-tAt (s*A) R₀ (outIndex i)/endpoint R₀=0 := by
    rw [(out_coords V₀.p_pos i R₀ L).1,div_self hω,sub_self]
  change OriginConfig q C
  refine ⟨?_,?_⟩
  · change Origin q (cfg.scope++[block table]) C.row
    exact new_origin cfg S G (outIndex i) H.current C.row ht hcap rfl hCopy.ge
      (fun h => (h hRetain).elim) hNew (ht.le.trans hStep.2.2.2.2.1)
  · intro a row hFind
    change Scope.getRow (cfg.scope++[block table]) a=some row at hFind
    change Origin q (cfg.scope++[block table]) row
    by_cases hi : a.1<cfg.scope.length
    · rw [Scope.getRow_append_of_inside _ _ _ hi] at hFind
      exact append_old_origin (H.stored a row hFind) _
    · have hi' := Scope.getRow_inside (show (Scope.getRow (cfg.scope++[block table]) a).isSome from by rw [hFind]; rfl)
      have he : a.1=cfg.scope.length := by simp only [List.length_append,List.length_cons,List.length_nil,zero_add] at hi'; omega
      rcases a with ⟨j,key⟩
      change j=cfg.scope.length at he
      subst j
      rw [Scope.getRow_append_index] at hFind
      cases key with
      | inl j => simp [block] at hFind
      | inr j =>
        have hrw : table j=row := Option.some.inj hFind
        rw [← hrw]
        exact new_origin cfg S G j H.current _ ht hcap rfl
          ((hStep.2.2.2.1.trans hStep.2.2.2.2.1).trans_eq (hNew j).symm)
          (fun _ => hStep.2.2.2.2.1.trans_eq (hNew j).symm) hNew
          (ht.le.trans hStep.2.2.2.2.1)

theorem live_origin {A K s d n : ℕ} {cfg : Config (s*A) d}
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hcut : A^2≤K)
    (live : Live A K s d n cfg) : OriginConfig (Precision.q A K) cfg := by
  let V₀ := fixed_parameters hA hK hdy hcut
  induction live with
  | root task X Z i => exact initial_origins V₀.q_range.1 V₀.q_range.2 X Z task i
  | @reference n cfg cfg' prev a h _ ih =>
    unfold referCfg at h
    cases ht : cfg.scope.getRow a with
    | none => rw [ht] at h; cases h
    | some row =>
      simp only [ht,Option.map_some,Option.some.injEq] at h
      subst cfg'
      exact ⟨ih.stored a row ht,ih.stored⟩
  | output prev S G i _ ih => exact output_origins hA hK hdy hcut prev S G i ih

/-- Exact positive-column weight loss for the real auxiliary call
target. This is the source input to the creator weighted maximum. -/
theorem live_reference_weight {A K s d n : ℕ} {cfg : Config (s*A) d}
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hcut : A^2≤K)
    (live : Live A K s d n cfg) {k : ℕ} (hk : 1≤k)
    (i : Fin cfg.row.refs.length) (hi : (cfg.row.refs.get i).2≠0) (dst : Config (s*A) d)
    (hd : referCfg cfg (cfg.row.refs.get i).1=some dst) :
    let q := Precision.q A K
    outputs q (k-1) (tau dst.row)≤(q^16)⁻¹*outputs q k (tau cfg.row) := by
  intro q
  let V₀ := fixed_parameters hA hK hdy hcut
  obtain ⟨target,hT,t,hPos,hCap,hLower,hNonneg,hUpper⟩ :=
    (live_origin hA hK hdy hcut live).current _ (List.get_mem _ i) hi
  have he : dst.row=target := by
    unfold referCfg at hd
    rw [hT] at hd
    exact (congrArg (fun c : Config (s*A) d => c.row) (Option.some.inj hd)).symm
  rw [he]
  exact reference_weight_upper V₀.q_range.1 V₀.q_range.2 hPos hCap hLower hNonneg hUpper k hk

/-- Weighted creator cost of the actual stored columns. The only
coefficient input is their absolute row bound, and the only error
input is the envelope on the genuine reference returns. -/
theorem live_weighted_shift_sum {A K s d n : ℕ} {cfg : Config (s*A) d}
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hcut : A^2≤K)
    (live : Live A K s d n cfg) {k : ℕ} (hk : 1≤k) {C E : ℝ}
    (hC : 0≤C) (hE : 0≤E) (err : Fin cfg.row.refs.length→ℝ) :
    let q := Precision.q A K
    let β := fun j : Fin cfg.row.refs.length => (cfg.row.refs.get j).2
    let b := outputs q k (tau cfg.row)
    let br := fun j : Fin cfg.row.refs.length =>
      outputs q (k-1) (tau (refTarget (liveDistinct live).1 j).row)
    (∑ j, |β j|)≤C*tau cfg.row →
    (∀ j, β j≠0 → err j≤br j*E) →
    (∑ j, |β j| * err j)≤(C*(q^32)⁻¹)*b*E := by
  intro q β b br hCoef hErr
  let V₀ := fixed_parameters hA hK hdy hcut
  have hq : 0<q := V₀.q_range.1
  obtain ⟨hr,_,hδ,hcap,_,_,_,_⟩ := live_geometry live hA hK hdy hcut
  have ht : 0≤tau cfg.row := mul_nonneg hr.le (by linarith)
  have hb : 0≤b := outputs_nonneg q k ht
  have hTau : tau cfg.row≤(q^16)⁻¹ := hcap.trans (cap_le hq)
  refine reference_shift_error hq hb hC hE hTau β err br hCoef ?_ hErr
  intro i hi
  exact live_reference_weight hA hK hdy hcut live hk i hi _
    (refTarget_is_refer (liveDistinct live).1 i)

end
end ColdStartV13.VisitReferenceBirthWeight

#print axioms ColdStartV13.VisitReferenceBirthWeight.live_origin
#print axioms ColdStartV13.VisitReferenceBirthWeight.live_reference_weight
#print axioms ColdStartV13.VisitReferenceBirthWeight.live_weighted_shift_sum
