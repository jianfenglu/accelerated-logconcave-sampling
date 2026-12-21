import ColdStartV13.VisitProjectionCache

/-!
# Pathwise cost of reading the entire physical projection cache

Even the concrete linear scan of all conditioned physical slots is cheap
at the manuscript's slack between the physical tree and the total visit
tree. This theorem charges one lookup per scheduled physical internal slot.
It is independent of the order those slots are requested in.
-/

namespace ColdStartV13.VisitProjectionRoutingBudget

open VisitArithmetic VisitTableArithmetic VisitProjectionWeights VisitProjectionCache
open VisitController Precision

noncomputable section

theorem weightLevels_pathLength {p : ℕ} (locals : List (VisitGrid.Clock p × ℝ))
    (k : ℕ) (xs : List (WeightedPath p)) (a : ℕ)
    (h : ∀ x ∈ xs, x.1.length ≤ a) :
    ∀ x ∈ weightLevels locals k xs, x.1.length ≤ a+k := by
  induction k generalizing xs a with
  | zero => simp [weightLevels]
  | succ k ih =>
    intro x hx
    simp only [weightLevels, List.mem_append] at hx
    rcases hx with hx | hx
    · exact (h x hx).trans (Nat.le_add_right _ _)
    · have h' (z : WeightedPath p) (hz : z ∈ nextLevel locals xs) : z.1.length ≤ a+1 := by
        obtain ⟨⟨path,w⟩,hparent,hchild⟩ := List.mem_flatMap.mp hz
        obtain ⟨⟨i,c⟩,_,he⟩ := List.mem_map.mp hchild
        subst z
        exact Nat.add_le_add_right (h _ hparent) 1
      have hh := ih _ (a+1) h' x hx
      omega

theorem physicalWeights_pathLength (p H : ℕ) (hH : 1 ≤ H) (x : WeightedPath p)
    (hx : x ∈ physicalWeights p H) : x.1.length ≤ H := by
  have hr (y : WeightedPath p) (hy : y ∈ rootWeights p) : y.1.length ≤ 1 := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
    exact le_rfl
  have h := weightLevels_pathLength (localWeights p) (H-1) (rootWeights p) 1 hr x hx
  omega

def routeAllRun {p d : ℕ} (entries : Cache p d) (schedule : List (WeightedPath p)) :
    Exec (List (Option (Vec d))) :=
  mapRun (fun w => cacheReadRun w.1 entries) schedule

theorem routeAllRun_exact {p d : ℕ} (entries : Cache p d) (schedule : List (WeightedPath p)) :
    (routeAllRun entries schedule).value = schedule.map (fun w => cacheRead w.1 entries) := by
  simp only [routeAllRun, mapRun_exact, cacheReadRun_exact]

theorem routeAllRun_count {p d : ℕ} (entries : Cache p d) (schedule : List (WeightedPath p))
    (H : ℕ) (h : ∀ x ∈ schedule, x.1.length ≤ H) :
    (routeAllRun entries schedule).tape.length ≤ schedule.length*entries.length*(10*H+1) := by
  apply (mapRun_cost_le _ _ (entries.length*(10*H+1)) ?_).trans_eq
  · exact (Nat.mul_assoc ..).symm
  · intro x hx
    exact (cacheReadRun_count x.1 entries).trans (Nat.mul_le_mul_left _ (by have hh := h _ hx; omega))

private theorem pow_budget {A K s : ℕ} (hA : 90 ≤ A) (hK : 16 ≤ K)
    (hdy : K = 2^s) (hcut : A^2 ≤ K) :
    let p := s*A
    let H := K/2
    let T := (physicalWeights p H).length
    T*T*(10*H+1) ≤ n A K^(K-1) := by
  dsimp only
  let p := s*A
  let M := (2^p:ℕ)
  let H := K/2
  let C := M^2+1
  let T := (physicalWeights p H).length
  let m := n A K
  have hp : 4 ≤ p := (exponent_ge_four hK hdy).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hm : m = M^4 := by unfold m n M p; rw [M₀_dyadic hdy]
  have hM : 16 ≤ M := by
    unfold M
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hp
  have hN : 4096 ≤ m :=
    (show 4096 ≤ 16^4 by decide).trans ((Nat.pow_le_pow_left hM 4).trans_eq hm.symm)
  have hk : K ≤ m :=
    (Nat.le_self_pow (by omega : A ≠ 0) K).trans (Nat.le_self_pow (by decide) _)
  have hH : H ≤ m := (Nat.div_le_self ..).trans hk
  have hH1 : 1 ≤ H := by unfold H; omega
  have hC1 : 1 ≤ C := by unfold C; omega
  have hC : C ≤ M^3 := by
    have hh : 1 ≤ M^2 := Nat.pow_pos (by omega)
    have hmul := Nat.mul_le_mul_left (M^2) (show 2 ≤ M by omega)
    change M^2+1 ≤ M^3
    rw [pow_succ M 2]
    omega
  have hx : T ≤ H*C^H := by
    have hh := physicalWeights_length_bound p H
    change T ≤ (H-1)*C^(H-1+1) at hh
    rw [Nat.sub_add_cancel hH1] at hh
    exact hh.trans (Nat.mul_le_mul_right _ (Nat.sub_le ..))
  have hsq : 10*H+1 ≤ m^2 := by
    have h11 := Nat.mul_le_mul_right m (show 11 ≤ m by omega)
    rw [pow_two]
    omega
  have h4 := Nat.mod_eq_zero_of_dvd (four_dvd hK hdy)
  have he : 6*H = 4*(3*(K/4)) := by unfold H; omega
  have hX : (C^H)^2 ≤ m^(3*(K/4)) := calc
    _ ≤ ((M^3)^H)^2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hC H) 2
    _ = M^(6*H) := by rw [← pow_mul, ← pow_mul]; congr 1; omega
    _ = (M^4)^(3*(K/4)) := by rw [he, pow_mul]
    _ = _ := by rw [hm]
  have hbig : 20 ≤ K := (show 20 ≤ A^2 by nlinarith).trans hcut
  have hs : 4+3*(K/4) ≤ K-1 := by omega
  change T*T*(10*H+1) ≤ m^(K-1)
  calc
    _ ≤ (H*C^H)*(H*C^H)*m^2 := Nat.mul_le_mul (Nat.mul_le_mul hx hx) hsq
    _ = H^2*(C^H)^2*m^2 := by ring
    _ ≤ m^2*m^(3*(K/4))*m^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left hH 2) hX)
    _ = m^(4+3*(K/4)) := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) hs

theorem routePhysical_cost {A K s d : ℕ} (hA : 90 ≤ A) (hK : 16 ≤ K)
    (hdy : K = 2^s) (hcut : A^2 ≤ K) (entries : Cache (s*A) d)
    (h : entries.length ≤ (physicalWeights (s*A) (K/2)).length) :
    (routeAllRun entries (physicalWeights (s*A) (K/2))).tape.length ≤ n A K^(K-1) := by
  have hH : 1 ≤ K/2 := by omega
  apply (routeAllRun_count entries (physicalWeights (s*A) (K/2)) (K/2)
    (physicalWeights_pathLength _ _ hH)).trans
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)).trans (pow_budget hA hK hdy hcut)

end
end ColdStartV13.VisitProjectionRoutingBudget
