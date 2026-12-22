import BurnsideOdd.Tau10.RowConstruction_form
import BurnsideOdd.Tau10.FirstTurnTypeTwo

namespace BurnsideOdd.TenRows.RowConstruction

open S47 S47h P719a AnchS Sp12E CLB3 TowerFull

variable {m n τ : ℕ} {R : ℕ∞}

def firstAt (T : TowerFull m n τ 0 R) (i : ℕ) : Ordinary (Fin m × Bool) :=
  fun a L l d₁ d₂ d₃ => ∃ v₀ Y, T.TurnP1 i a L l d₁ d₂ d₃ v₀ Y

def forwardAt (T : TowerFull m n τ 0 R) (i : ℕ) : Forward (Fin m × Bool) :=
  fun a u L R l p d e ρ => ρ ≠ [] → d ≠ [] → ∃ d₂ d₃ v₀ Y e₁ e₂ K tail,
    T.TurnP1 i a L l p d₂ d₃ v₀ Y ∧ T.toTower.Tri i e₁ e₂ e ∧
    u=FreeGroup.invRev v₀ ++ tail ∧ d₃=d++e₁++K ∧ tail=FreeGroup.invRev K++e₂++ρ ∧
    FreeGroup.reduce (l++d++e₁++(e₂++(ρ++R))) = l++d++e₁++(e₂++(ρ++R))

theorem small_at (T : TowerFull m n τ 0 R) (r S : ℕ) (hr : 1 ≤ r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (h3 : T.toTower.IH3At r) (hτn : τ ≤ n) (hτ : 1 ≤ τ) :
    SmallClass (firstAt T (r-1)) (T.toTower.ctxS r S) := by
  obtain ⟨i, rfl⟩ : ∃ i, r = i + 1 := ⟨r - 1, by omega⟩
  have hi : (i : ℕ∞) ≤ R := by simpa using hR
  have hS : T.toTower.SideFree i := T.toTower.sideFree_zero i h3
  intro a ha L u R v hA hmax hv hτu small
  have ha' : (List.replicate n a).flatten ∈ T.Rel (i + 1) := ha
  obtain ⟨hal, -⟩ := T.toTower.root_facts h3 ha'
  have hmL : ∀ (L₀ : Wd m) (c : Fin m × Bool), L = L₀ ++ [c] → ¬ FracPower a ([c] ++ u) := by
    intro L₀ c hL hf
    have h := (hmax.2 [c] [] L₀ R hL (by simp) ⟨a, ha, by simpa using hf⟩).1
    exact List.cons_ne_nil _ _ h
  have hmR : ∀ (R₀ : Wd m) (c : Fin m × Bool), R = [c] ++ R₀ → ¬ FracPower a (u ++ [c]) := by
    intro R₀ c hR hf
    have h := (hmax.2 [] [c] L R₀ (by simp) hR ⟨a, ha, by simpa using hf⟩).2
    exact List.cons_ne_nil _ _ h
  obtain ⟨w, hw, hvw⟩ := hv
  have hu : u <+: (List.replicate n a).flatten := ⟨w, hw⟩
  have hun : u.length ≤ n * a.length := by
    have := hu.length_le
    rwa [length_flatten_replicate] at this
  have hvw' : v = FreeGroup.invRev w := hvw.trans (TowerGlue.winv_linv w)
  have hcompl : TurnCompl n a u v := by
    left
    rw [hvw', FreeGroup.invRev_invRev]
    exact hw
  have hA' : L ++ u ++ R ∈ T.Can i := hA
  have hτpos : 0 < τ * a.length := Nat.mul_pos (by omega) hal

  have front : (List.replicate τ a).flatten <+: u :=
    List.prefix_of_prefix_length_le (TowerFull.pow_prefix_le hτn) hu
      (by rw [length_flatten_replicate]; exact hτu)
  obtain ⟨rest,hrest⟩ := front
  have lcan : L ++ (List.replicate τ a).flatten ++ (rest ++ R) ∈ T.Can i := by
    rw [← hrest] at hA'; simpa only [List.append_assoc] using hA'
  change u++w=(List.replicate n a).flatten at hw
  have block : ∀ L₀ a₀ c, L = L₀ ++ [c] → a ≠ a₀ ++ [c] := by
    intro L₀ a₀ c hL ac
    apply hmL L₀ c hL
    refine ⟨n+1,a₀,w,?_⟩
    rw [List.replicate_succ,List.flatten_cons,← hw,ac]
    simp only [List.append_assoc]
  obtain ⟨l,d₁,d₂,d₃,v₀,Y,first⟩ := T.turnP1_exists hi h3 hS hτn ha' lcan block
  obtain ⟨_,rem,e₁,e₂,e₃,r,_,_,_,t⟩ := first.type2 hi h3 hS hτn ha' hA' hmR hw hτu small
  rw [hvw']
  refine ⟨l,d₁,d₂,d₃,rem,e₁,e₂,e₃,r,⟨t.hL,t.hR,t.hv,t.hres,t.hne,t.triD,t.triE⟩,
    ⟨v₀,Y,first⟩,?_⟩
  change u.length + 2*(τ*a.length) ≤ n*a.length at small
  change u.length < n*a.length
  omega

end BurnsideOdd.TenRows.RowConstruction
