import BurnsideOdd.Sp12XGrid
import Mathlib.Data.Fintype.Pigeonhole

namespace BurnsideOdd.Sp12X

open RankCtx RankR S71 GapMid RunCls

variable {α : Type*} {m : ℕ}

def FiveNine (C : RankCtx (Fin m × Bool)) (W : Wd m) : Prop :=
  ∃ (ps pe : Fin 5 → ℕ) (rs re : Fin 9 → ℕ),
    (∀ j, ∃ c ∈ C.Root, FracPower c (S71d.seg W (ps j) (pe j))) ∧
    (∀ j, P719a.Lr (S71d.seg W (rs j) (re j))) ∧
    ∀ x < W.length, (∃ j, ps j ≤ x ∧ x < pe j) ∨ (∃ j, rs j ≤ x ∧ x < re j)

private def Spells (W : List α) (s : ℕ) (u : List α) :=
  ∃ P Q, W=P++u++Q ∧ P.length=s

private theorem Spells.nest {W u v : List α} {s t : ℕ} (h : Spells W s u)
    (h' : Spells u t v) : Spells W (s+t) v := by
  obtain ⟨P,Q,eq,l⟩ := h
  obtain ⟨P',Q',eq',l'⟩ := h'
  exact ⟨P++P', Q'++Q, by rw [eq,eq']; simp [List.append_assoc], by simp [l,l']⟩

private theorem Spells.inside {W u : List α} {i s e : ℕ} (h : Spells W i u)
    (le : s ≤ i) (ge : i+u.length ≤ e) : u <:+: S71d.seg W s e := by
  obtain ⟨P,Q,eq,l⟩ := h
  have seg := GapMid.seg_eq eq
  rw [l] at seg
  exact seg ▸ S71d.seg_sub W le ge

private theorem spells_pow (Y : List α) {j k N : ℕ} (h : j+k ≤ N) :
    Spells (GapMid.pw Y N) (j*Y.length) (GapMid.pw Y k) := by
  refine ⟨GapMid.pw Y j,GapMid.pw Y (N-(j+k)),?_,length_pw ..⟩
  rw [← pw_add,← pw_add,show j+k+(N-(j+k))=N by omega]

private theorem pigeon {a b : ℕ} (h : b<a) (f : Fin a → Fin b) :
    ∃ i j, i<j ∧ f i=f j := by
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa using h)
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact ⟨i,j,lt,eq⟩
  · exact ⟨j,i,gt,eq.symm⟩

theorem no_period_and_square {m n k : ℕ} (T : TowerFull m n 12 0 (k : ℕ∞))
    (hn : 449 ≤ n) {V a₀ a₁ G c F : Wd m} {kr mm : ℕ} (nr : NonRoot T V)
    (d : R78Data T V a₀ a₁ G kr mm) (hc : c ∈ (ctxR T).Root) (hf : FracPower c F) :
    ¬ (V.rotate kr ++ (a₀++a₁) ++ (a₀++a₁)) <:+: F := by
  let a := a₀++a₁
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  have prim := S71.primitive_rotate nr.1 kr
  have ha := d.1
  have h₁ := List.length_pos_of_ne_nil d.2.1
  have h0 : a₀.length < a.length := by dsimp [a]; rw [List.length_append]; omega
  have sep (j : ℕ) : ¬ GapMid.pw a 12 <:+: c.rotate j :=
    ax.cor_4_6 a ha _ (ax.root_rotate c hc j)
  rw [d.2.2.2.1] at prim ⊢
  rcases d.2.2.2.2 with rfl | maximal
  · simp only [List.append_nil] at prim ⊢
    exact S71b.tail_right (ax.root_primitive _ ha) (List.prefix_append _ _) h0 prim
      (by decide : 4 ≤ 12) d.2.2.1 (ax.root_primitive c hc) sep hf
  · by_cases empty : G=[]
    · subst G
      simp only [List.append_nil] at prim ⊢
      exact S71b.tail_right (ax.root_primitive _ ha) (List.prefix_append _ _) h0 prim
        (by decide : 4 ≤ 12) d.2.2.1 (ax.root_primitive c hc) sep hf
    · exact lemma_7_6_2_list (ax.root_primitive _ ha) (List.prefix_append _ _) h0
        (by decide : 2 ≤ 12) d.2.2.1 empty maximal prim sep hf

theorem rankTwo_no_cover {m n : ℕ} (T : TowerFull m n 12 0 (1 : ℕ∞))
    (hn : 449 ≤ n) {V a₀ a₁ G : Wd m} {kr mm : ℕ} (nr : NonRoot T V)
    (d : R78Data T V a₀ a₁ G kr mm) : ¬ FiveNine (ctxR T) (GapMid.pw V 12) := by
  classical
  let a := a₀++a₁
  let Y := V.rotate kr
  let W := GapMid.pw V 12
  let offset := (V.take (kr % V.length)).length
  have frame : Spells W offset (GapMid.pw Y 11) := ⟨_,_,GapMid.pw_rotate V kr 11,rfl⟩
  have eqY : Y=GapMid.pw a mm ++ a₀ ++ G := d.2.2.2.1
  have ha : a ∈ (ctxR T).Root := d.1
  have prim := (hyps T (by omega) (by decide) (by omega)).1.root_primitive a ha
  have len := Low.root_len_two T (by omega) ha
  have nonrun : ¬ P719a.Lr a := by
    intro lr
    rcases P719a.lr_eq_rep lr with e | ⟨c,e⟩
    · rw [e] at len; simp at len
    · have := prim [c] a.length (by rwa [List.flatten_replicate_singleton])
      omega
  have enough := d.2.2.1
  have twelve : 12*a.length ≤ Y.length := by
    have mult := Nat.mul_le_mul_right a.length enough
    calc
      _ ≤ mm*a.length := mult
      _ ≤ Y.length := by rw [eqY]; simp only [List.length_append,length_pw]; omega
  let start (i : ℕ) := offset + i*Y.length
  let test (i j : ℕ) := start (2*i) + (2+j)*a.length
  have inpower (i k : ℕ) (h : i+k ≤ 11) :
      Spells W (start i) (GapMid.pw Y k) := frame.nest (spells_pow Y h)
  have inMark (j : ℕ) (h : j < 12) : Spells Y (j*a.length) a := by
    have happ : Spells Y 0 (GapMid.pw a mm) := ⟨[],a₀++G,by simp [eqY,List.append_assoc],rfl⟩
    have r := happ.nest (spells_pow a (k:=1) (by omega : j+1 ≤ mm))
    simpa [GapMid.pw] using r
  have atTest (i : Fin 6) (j : Fin 10) : Spells W (test i j) a := by
    have row : Spells W (start (2*i.val)) Y := by
      simpa [GapMid.pw] using inpower (2*i.val) 1 (by omega)
    exact row.nest (inMark (2+j.val) (by omega))
  have bridge (i : ℕ) (h : i+2 ≤ 11) : Spells W (start i) (Y++a++a) := by
    have split : ∃ rest, Y=a++a++rest := by
      rw [eqY,show mm=2+(mm-2) by omega,pw_add]
      exact ⟨GapMid.pw a (mm-2) ++ a₀ ++ G,by simp [GapMid.pw,List.append_assoc]⟩
    obtain ⟨rest,er⟩ := split
    have inside : Spells (GapMid.pw Y 2) 0 (Y++a++a) := by
      refine ⟨[],rest,?_,rfl⟩
      change Y ++ (Y ++ []) = _
      conv_lhs => arg 2; rw [er]
      simp only [List.append_assoc,List.nil_append,List.append_nil]
    simpa using (inpower i 2 h).nest inside
  rintro ⟨ps,pe,rs,re,frac,runs,cover⟩
  have pick (i : Fin 6) : ∃ (j : Fin 10) (s : Fin 5), ps s ≤ test i j ∧ test i j < pe s := by
    by_contra! miss
    have hits (j : Fin 10) : ∃ s, rs s ≤ test i j ∧ test i j < re s := by
      obtain ⟨P,Q,eq,l⟩ := atTest i j
      have inside : test i j < W.length := by rw [eq]; simp only [List.length_append]; omega
      rcases cover _ inside with ⟨s,le,lt⟩ | hit
      · exact (not_lt_of_ge (miss j s le) lt).elim
      · exact hit
    choose slot hit using hits
    obtain ⟨j,k,lt,eq⟩ := pigeon (by decide : 9<10) slot
    have le := (hit j).1
    have ge := (hit k).2
    rw [← eq] at ge
    have sep : test i j+a.length ≤ test i k := by
      have := Nat.mul_le_mul_right a.length (show (2+j.val)+1 ≤ 2+k.val by omega)
      simp only [Nat.add_mul,Nat.one_mul] at this
      dsimp [test]; simp only [Nat.add_mul]; omega
    exact nonrun (P719a.lr_infix (runs _) ((atTest i j).inside le (by omega)))
  choose j tile hit using pick
  obtain ⟨i,k,lt,eq⟩ := pigeon (by decide : 5<6) tile
  obtain ⟨c,hc,hf⟩ := frac (tile i)
  apply no_period_and_square T hn nr d hc hf
  have left := (hit i).1
  have right := (hit k).2
  rw [← eq] at right
  apply (bridge (2*i.val+1) (by omega)).inside
  · apply left.trans
    have l := Nat.mul_le_mul_right a.length (show 2+(j i).val ≤ 12 by omega)
    dsimp [test,start]; rw [Nat.add_mul (2*i.val) 1]; omega
  · have move := Nat.mul_le_mul_right Y.length (show 2*i.val+2 ≤ 2*k.val by omega)
    have two := Nat.mul_le_mul_right a.length (show 2 ≤ 2+(j k).val by omega)
    simp only [Nat.add_mul] at move
    change start (2*i.val+1) + (Y++a++a).length ≤ _
    simp only [List.length_append,start,Nat.add_mul,Nat.one_mul]
    change _ + (2*k.val)*Y.length + (2+(j k).val)*a.length < pe (tile i) at right
    omega

end BurnsideOdd.Sp12X
