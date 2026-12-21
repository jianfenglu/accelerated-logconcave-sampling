import ColdStartV13.VisitCoefficientNorms
import ColdStartV13.VisitAuxiliaryContraction
import ColdStartV13.VisitScheduledAccuracy

/-! Exact absolute mass of the real retained list. An output copy pays
for one new block only; a stored grid row has nonshrinking reference
scale, hence charges at most one additional block. -/
namespace ColdStartV13.VisitRetainedAbsoluteMass

open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitScales
open ColdStartV13.VisitShift ColdStartV13.VisitCoefficients ColdStartV13.VisitStorageBridge
open ColdStartV13.VisitAuxiliaryContraction ColdStartV13.VisitCoefficientNorms
open ColdStartV13.ComparisonTableBounds ColdStartV13.VisitScheduledAccuracy
open scoped BigOperators

noncomputable section

variable {p d : ℕ}

def mass (row : Stored p d) : ℝ := (row.refs.map fun a => |a.2|).sum

private theorem sum_list {n : ℕ} (f : Fin n→ℝ) :
    ((List.finRange n).map f).sum=∑ i,f i := (Fin.sum_univ_def f).symm

private theorem list_scale (xs : List (Addr p×ℝ)) (a : ℝ) :
    (xs.map fun x => |a*x.2|).sum=|a| *(xs.map fun x => |x.2|).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,mul_add]
    rw [abs_mul,ih]

theorem mass_eq_fin (row : Stored p d) : mass row=∑ j : Fin row.refs.length, |(row.refs.get j).2| := by
  have he : List.ofFn (fun j : Fin row.refs.length => |(row.refs.get j).2|) =
      row.refs.map (fun a => |a.2|) := by
    change List.ofFn ((fun a : Addr p×ℝ => |a.2|) ∘ row.refs.get) = _
    rw [← List.map_ofFn,List.ofFn_get]
  rw [mass,← he,List.sum_ofFn]

private theorem grid_mass (q L : ℝ) (cfg : Config p d) (S G : Vec d) (j : Cube p) :
    let R₀ := R q (cfg.row.radius*cfg.row.speed)
    mass (gridRows q L cfg S G j) =
      |retained R₀ (tAt p R₀ j)| *mass cfg.row+
        ∑ l, |coefficient p cfg.row.radius cfg.row.speed R₀ L j l| := by
  intro R₀
  unfold mass gridRows
  simp only [List.map_append,List.sum_append,List.map_map,Function.comp_def]
  rw [list_scale,allCube_sum]
  rfl

private theorem root_mass (hp : 1≤p) (X Z : Vec d) (i : Clock p) :
    mass (initialStored X Z i)≤(1/4:ℝ) := by
  unfold mass initialStored
  simp only [List.map_map,Function.comp_def]
  rw [sum_list]
  exact (actual_rootMatrix_absolute_row_sum hp i).trans_eq (by norm_num)

private theorem root_product_lower (X Z : Vec d) (i : Clock p) :
    1/4≤(initialStored X Z i).radius*(initialStored X Z i).speed := by
  obtain ⟨hv,hv1⟩ := QuadratureError.node_mem_unitInterval ((2^p)^2) i
  have hsq : (Quadrature.node ((2^p)^2) i/2)^2≤1/4 := by nlinarith
  have hR : (1:ℝ)/2≤√(1-(Quadrature.node ((2^p)^2) i/2)^2) :=
    (Real.le_sqrt (by norm_num) (by linarith)).2 (by linarith)
  change 1/4≤√(1-(Quadrature.node ((2^p)^2) i/2)^2)*(1/2)
  linarith

variable {A K s n : ℕ} {cfg : Config (s*A) d}

set_option maxHeartbeats 700000 in
theorem live_new_block_l1 (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hcut : A^2≤K)
    (live : Live A K s d n cfg) (j : Cube (s*A)) :
    let q := Precision.q A K
    let τ := cfg.row.radius*cfg.row.speed
    (∑ l, |coefficient (s*A) cfg.row.radius cfg.row.speed (R q τ)
      (Precision.bits A K s) j l|)≤(q^15)⁻¹*τ := by
  intro q τ
  let L : ℝ := Precision.bits A K s
  let V₀ := fixed_parameters hA hK hdy hcut
  obtain ⟨hq,hq2⟩ := V₀.q_range
  obtain ⟨hr,hr1,hδ,_,hR,hRlo,hR1,hL⟩ := live_geometry live hA hK hdy hcut
  obtain ⟨hAlpha,hSize⟩ := scheduled_precision V₀ (by omega) hRlo hR1
  let R₀ := R q τ
  let w := coefficient (s*A) cfg.row.radius cfg.row.speed R₀ L j
  have hw : normRow w≤112*τ/(R₀^2*L) :=
    coefficient_bound hr.le hr1 hδ hR hR1 hL hAlpha hSize j
  have hτ : 0≤τ := mul_nonneg hr.le (by linarith)
  have hCard : (Fintype.card (Cube (s*A)):ℝ)≤8*q⁻¹ := by
    have hN0 : 0<Precision.n A K := by
      unfold Precision.n Precision.M₀
      exact pow_pos (pow_pos (by omega) _) _
    have hN : (Precision.n A K:ℝ)≥1 := by exact_mod_cast (show 1≤Precision.n A K from hN0)
    have hNq : (Precision.n A K:ℝ)≤q⁻¹ := by
      change (Precision.n A K:ℝ)≤(((Precision.n A K:ℝ)^K)⁻¹)⁻¹
      rw [inv_inv]
      simpa only [pow_one] using pow_le_pow_right₀ hN (show 1≤K by omega)
    have h := card_cube_le (s*A)
    have he : (2^(s*A):ℕ)^4=Precision.n A K := by unfold Precision.n; rw [Precision.M₀_dyadic hdy]
    rw [he] at h
    exact (by exact_mod_cast h : (Fintype.card (Cube (s*A)):ℝ)≤8*(Precision.n A K:ℝ)).trans
      (mul_le_mul_of_nonneg_left hNq (by norm_num))
  have hD : q^4≤R₀^2*L := by
    have hPower := pow_le_pow_left₀ (sq_nonneg q) hRlo 2
    rw [← pow_mul,show (2:ℕ)*2=4 by decide] at hPower
    exact hPower.trans (le_mul_of_one_le_right (sq_nonneg R₀) (by linarith))
  have h896 : (896:ℝ)≤(q^10)⁻¹ := by
    have h := inv_anti₀ (by positivity : 0<q^10) (pow_le_pow_left₀ (le_of_lt hq) hq2 10)
    norm_num at h
    linarith
  calc
    _ ≤ ∑ _j : Cube (s*A), normRow w :=
      Finset.sum_le_sum (fun j _ => abs_coordinate_le_row w j)
    _ = (Fintype.card (Cube (s*A)):ℝ)*normRow w := by simp
    _ ≤ (8*q⁻¹)*(112*τ/(R₀^2*L)) :=
      mul_le_mul hCard hw (normRow_nn _) (by positivity)
    _ ≤ (8*q⁻¹)*(112*τ/q^4) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) hD) (by positivity)
    _ = (896/q^5)*τ := by field_simp [show q≠0 from hq.ne']; ring
    _ ≤ (q^15)⁻¹*τ := by
      apply mul_le_mul_of_nonneg_right _ hτ
      calc
        _ ≤ (q^10)⁻¹/q^5 := div_le_div_of_nonneg_right h896 (by positivity)
        _ = _ := by rw [div_eq_mul_inv,← mul_inv,← pow_add]

def normalizedBound (q : ℝ) (n : ℕ) (row : Stored p d) : Prop :=
  mass row≤(((n:ℝ)+1)*(q^17)⁻¹)*(row.radius*row.speed)

structure MassBound (q : ℝ) (n : ℕ) (cfg : Config p d) : Prop where
  current : normalizedBound q n cfg.row
  stored : ∀ a r, cfg.scope.getRow a=some r → normalizedBound q n r

private def block (table : Cube p→Stored p d) : Key p→Option (Stored p d) :=
  Sum.elim (fun _ => none) (some ∘ table)

private theorem older {q : ℝ} (hq : 0≤q) {n : ℕ} {row : Stored p d} (h : normalizedBound q n row)
    (ht : 0≤row.radius*row.speed) : normalizedBound q (n+1) row := by
  unfold normalizedBound at *
  refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) ht)
  push_cast
  linarith

private theorem outer_bound {q t R₀ : ℝ} {n : ℕ} (hq : 0<q) (ht : 0≤t)
    (hR : q^2≤R₀) : (q^15)⁻¹*t≤(((n+1:ℕ):ℝ)+1)*(q^17)⁻¹*(t*R₀) := by
  have he : (q^15)⁻¹=(q^17)⁻¹*q^2 := by
    rw [show (17:ℕ)=15+2 by decide,pow_add,mul_inv,mul_assoc,
      inv_mul_cancel₀ (by positivity : q^2≠0),mul_one]
  rw [he]
  calc
    _ = (q^17)⁻¹*(t*q^2) := by ring
    _ ≤ (q^17)⁻¹*(t*R₀) := by gcongr
    _ ≤ _ := by
      rw [mul_assoc]
      have hRpos : 0≤R₀ := (sq_nonneg q).trans hR
      exact le_mul_of_one_le_left (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) (n+1)])

set_option maxHeartbeats 700000 in
private theorem output_preserves (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hcut : A^2≤K)
    (live : Live A K s d n cfg) (S G : Vec d) (i : Clock (s*A))
    (H : MassBound (Precision.q A K) n cfg) :
    MassBound (Precision.q A K) (n+1)
      (outputCfg cfg (gridRows (Precision.q A K) (Precision.bits A K s) cfg S G) i) := by
  let q := Precision.q A K
  let L : ℝ := Precision.bits A K s
  let τ := cfg.row.radius*cfg.row.speed
  let R₀ := R q τ
  let P := fixed_parameters hA hK hdy hcut
  let table := gridRows q L cfg S G
  obtain ⟨hq,hq2⟩ := P.q_range
  obtain ⟨hr,_,hδ,hcap,hR,hRlo,hR1,hL⟩ := live_geometry live hA hK hdy hcut
  change 0<R₀ at hR
  change q^2≤R₀ at hRlo
  change R₀≤1/2 at hR1
  change 2≤L at hL
  have ht : 0<τ := by unfold τ; positivity
  have hCoeff := live_new_block_l1 hA hK hdy hcut live
  have hV := (one_step hq hq2 ht hcap).2.2.2.2.1
  have hLocal : (q^15)⁻¹≤(q^17)⁻¹ := inv_anti₀ (by positivity)
    (pow_le_pow_of_le_one hq.le (hq2.trans (by norm_num)) (by decide))
  have hGrid (j : Cube (s*A)) : normalizedBound q (n+1) (table j) := by
    have hRet := (geometry hR hR1 hL j).retained_bounds.1
    have hRet' : retained R₀ (tAt (s*A) R₀ j)≤1 := by
      unfold retained
      have hh := (geometry hR hR1 hL j).time_lo
      have hω : 0≤endpoint R₀ := Real.sqrt_nonneg _
      exact sub_le_self _ (div_nonneg hh hω)
    have hMass : 0≤mass cfg.row := List.sum_nonneg (by
      intro x hx
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
      exact abs_nonneg _)
    have hτ : (table j).radius*(table j).speed=V q τ := by
      change (cfg.row.radius*scale (s*A) R₀ L j)*(V q τ/(cfg.row.radius*scale (s*A) R₀ L j))=_
      exact mul_div_cancel₀ _ (mul_pos hr (scale_bounds hR hR1 hL j).1).ne'
    have hC := H.current
    change mass cfg.row≤(((n:ℝ)+1)*(q^17)⁻¹)*τ at hC
    unfold normalizedBound
    rw [grid_mass q L cfg S G j,abs_of_nonneg hRet,hτ]
    refine (add_le_add ((mul_le_of_le_one_left hMass hRet').trans hC)
      ((hCoeff j).trans (mul_le_mul_of_nonneg_right hLocal ht.le))).trans ?_
    calc
      _ = (((n:ℝ)+2)*(q^17)⁻¹)*τ := by ring
      _ ≤ _ := by push_cast; rw [show (n:ℝ)+1+1=(n:ℝ)+2 by ring]; gcongr
  refine ⟨?_,?_⟩
  · unfold normalizedBound
    change mass (table (outIndex i))≤(((n+1:ℕ):ℝ)+1)*(q^17)⁻¹*
      ((table (outIndex i)).radius*cfg.row.speed)
    have hβ := (out_copy P.p_pos i hR hR1 L).1
    have hret := (out_copy P.p_pos i hR hR1 L).2
    change mass (table (outIndex i))≤(((n+1:ℕ):ℝ)+1)*(q^17)⁻¹*
      ((cfg.row.radius*scale (s*A) R₀ L (outIndex i))*cfg.row.speed)
    rw [grid_mass q L cfg S G (outIndex i), hret,abs_zero,zero_mul,zero_add,hβ]
    refine (hCoeff (outIndex i)).trans ?_
    exact (outer_bound (n:=n) hq ht.le hRlo).trans_eq (by unfold τ; ring)
  · intro a row hFind
    change Scope.getRow (cfg.scope++[block table]) a=some row at hFind
    by_cases hi : a.1<cfg.scope.length
    · rw [Scope.getRow_append_of_inside _ _ _ hi] at hFind
      have hR := (live.ready P (by omega)).stored a row hFind
      have hs := hR.shape.bounds hq hq2
      exact older hq.le (H.stored a row hFind) (mul_nonneg hs.1.le (by linarith [hs.2.2.1]))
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
        exact hrw ▸ hGrid j

theorem live_mass_bound (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hcut : A^2≤K)
    (live : Live A K s d n cfg) : MassBound (Precision.q A K) n cfg := by
  let P := fixed_parameters hA hK hdy hcut
  obtain ⟨hq,hq2⟩ := P.q_range
  have hInv : 1≤((Precision.q A K)^17)⁻¹ := by
    simpa only [inv_one] using inv_anti₀ (by positivity : 0<(Precision.q A K)^17)
      (pow_le_one₀ hq.le (hq2.trans (by norm_num)) (n:=17))
  have hRoot (X Z : Vec d) (i : Clock (s*A)) :
      normalizedBound (Precision.q A K) 0 (initialStored X Z i) := by
    unfold normalizedBound
    simp only [Nat.cast_zero,zero_add,one_mul]
    exact (root_mass P.p_pos X Z i).trans ((root_product_lower X Z i).trans
      (le_mul_of_one_le_left (by linarith [root_product_lower X Z i]) hInv))
  induction live with
  | root task X Z i =>
    refine ⟨hRoot X Z i,?_⟩
    rintro ⟨k,key⟩ row h
    cases k with
    | zero =>
      cases key with
      | inl j =>
        have he : row=initialStored X Z j := by simpa [initialCfg,initialScope,Scope.getRow] using h.symm
        exact he ▸ hRoot X Z j
      | inr j => simp [initialCfg,initialScope,Scope.getRow] at h
    | succ k => simp [initialCfg,initialScope,Scope.getRow] at h
  | @reference n cfg cfg' prev a h _ ih =>
    unfold referCfg at h
    cases ht : cfg.scope.getRow a with
    | none => rw [ht] at h; cases h
    | some r =>
      simp only [ht,Option.map_some,Option.some.injEq] at h
      subst cfg'
      have hReady := prev.ready P (by omega)
      have hpos (a) (row) (ha : cfg.scope.getRow a=some row) : 0≤row.radius*row.speed := by
        have hs := (hReady.stored a row ha).shape.bounds hq hq2
        exact mul_nonneg hs.1.le (by linarith [hs.2.2.1])
      exact ⟨older hq.le (ih.stored a r ht) (hpos a r ht),
        fun a row hr => older hq.le (ih.stored a row hr) (hpos a row hr)⟩
  | output prev S G i _ ih => exact output_preserves hA hK hdy hcut prev S G i ih

/-- The closed source absolute-row constant for every live stored
array, with no unproved retained-support or norm assumption. -/
theorem live_retained_absolute_sum (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hcut : A^2≤K)
    (live : Live A K s d n cfg) (hn : n<K/2) :
    let q := Precision.q A K
    (∑ j : Fin cfg.row.refs.length, |(cfg.row.refs.get j).2|)≤(q^18)⁻¹*(cfg.row.radius*cfg.row.speed) := by
  intro q
  have hq : 0<q := Precision.q_pos (by omega)
  have hM := (live_mass_bound hA hK hdy hcut live).current
  rw [← mass_eq_fin]
  refine hM.trans ?_
  have hN : (n:ℝ)+1≤q⁻¹ := by
    have h := schedule_depth_le_inverse_q hK (show 1≤A by omega)
    have h' : ((n+1:ℕ):ℝ)≤K := by exact_mod_cast (show n+1≤K by omega)
    simpa only [Nat.cast_add,Nat.cast_one] using h'.trans h
  have hGeo := live_geometry live hA hK hdy hcut
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg hGeo.1.le (by linarith [hGeo.2.2.1]))
  calc
    _ ≤ q⁻¹*(q^17)⁻¹ := mul_le_mul_of_nonneg_right hN (by positivity)
    _ = _ := by rw [← mul_inv,← pow_succ']

end
end ColdStartV13.VisitRetainedAbsoluteMass

#print axioms ColdStartV13.VisitRetainedAbsoluteMass.live_new_block_l1
#print axioms ColdStartV13.VisitRetainedAbsoluteMass.live_retained_absolute_sum
