import BurnsideOdd.Sp12XAnchor

namespace BurnsideOdd.Sp12X

open RankCtx RankR Ind GapMid Sp12C S71 RunCls

variable {α : Type*}

def CellCap (Y W : List α) (b : ℕ) : Prop := ¬ GapMid.pw Y (b+1) <:+: W

private theorem cap_append {Y L R : List α} {a b : ℕ}
    (l : CellCap Y L a) (r : CellCap Y R b) : CellCap Y (L++R) (a+b+1) := by
  have eq (i : ℕ) : Pat Y Y i = GapMid.pw Y (i+1) := (GapMid.pw_succ' Y i).symm
  exact (by simpa only [eq] using (GapMid.concat_budget (X₁ := []) (by simp : Y=Y++[])
    (w₁ := a) (w₂ := b) (by rwa [eq]) (by rwa [eq])) : ¬ _ <:+: _)

private theorem cap_left {Y W : List α} {b : ℕ} (ws : List (List α))
    (free : ∀ t ∈ ws, ¬ Y <:+: t) (cap : CellCap Y W b) :
    CellCap Y (ws.flatten ++ W) (ws.length+b) := by
  induction ws with
  | nil => simpa using cap
  | cons t ts ih =>
    have no : CellCap Y t 0 := by simpa [CellCap,GapMid.pw] using free t (by simp)
    have h := cap_append no (ih (fun z hz => free z (by simp [hz])))
    simpa only [List.flatten_cons,List.length_cons,List.append_assoc,Nat.zero_add,
      Nat.add_right_comm] using h

private theorem cap_right {Y W : List α} {b : ℕ} (ws : List (List α))
    (free : ∀ t ∈ ws, ¬ Y <:+: t) (cap : CellCap Y W b) :
    CellCap Y (W ++ ws.flatten) (b+ws.length) := by
  induction ws generalizing b W with
  | nil => simpa using cap
  | cons t ts ih =>
    have no : CellCap Y t 0 := by simpa [CellCap,GapMid.pw] using free t (by simp)
    have h := ih (fun z hz => free z (by simp [hz])) (cap_append cap no)
    simpa only [List.flatten_cons,List.length_cons,List.append_assoc,Nat.add_zero,
      Nat.add_assoc,Nat.add_comm 1] using h

def PS (C : RankCtx α) (W : List α) : Prop :=
  (∃ b ∈ C.Root, FracPower b W) ∨ ∀ b ∈ C.Root, ¬ GapMid.pw b 12 <:+: W

private theorem passing_not_in {C : RankCtx α} {Y W : List α}
    (p : Passes C Y) (t : PS C W) : ¬ Y <:+: W := by
  intro hit
  rcases t with ⟨b,hb,hf⟩ | free
  · exact p.2 b hb (S47.frac_sub hf hit)
  · obtain ⟨b,hb,sub⟩ := p.1
    exact free b hb (sub.trans hit)

structure GridRow (C : RankCtx α) (V L R : List α) where
  before : List (List α)
  between : List (List α)
  afterArm : List (List α)
  leftArm : List α
  rightArm : List α
  inLeft : leftArm <:+: L
  inRight : rightArm <:+: R
  word : GapMid.pw V 12 = before.flatten ++ leftArm ++ between.flatten ++ rightArm ++ afterArm.flatten
  other : ∀ t ∈ before ++ between ++ afterArm, PS C t

def GridRow.boundaries {C : RankCtx α} {V L R : List α} (g : GridRow C V L R) : ℕ := g.before.length+g.between.length+g.afterArm.length+1

theorem row_count {C : RankCtx α} {V L R : List α} (g : GridRow C V L R) {i l r : ℕ}
    (p : Passes C (V.rotate i))
    (hl : CellCap (V.rotate i) g.leftArm l) (hr : CellCap (V.rotate i) g.rightArm r) :
    11 ≤ g.boundaries+l+r := by
  have free (t) (mem : t ∈ g.before ++ g.between ++ g.afterArm) := passing_not_in p (g.other t mem)
  have left := cap_left g.before (fun t ht => free t (by simp [ht])) hl
  have middle := cap_right g.between (fun t ht => free t (by simp [ht])) left
  have both := cap_append middle hr
  have all := cap_right g.afterArm (fun t ht => free t (by simp [ht])) both
  rw [← g.word] at all
  unfold CellCap at all
  by_contra! small
  have bound : g.before.length+l+g.between.length+r+1+g.afterArm.length+1 ≤ 11 := by
    unfold GridRow.boundaries at small; omega
  apply all
  exact (TowerFull.pow_prefix_le bound).isInfix.trans ⟨_,_,(GapMid.pw_rotate V i 11).symm⟩

structure ArmBounds (g : GridRow C V L R) (i : ℕ) : Prop where
  bounds : ∃ N eL eR gL gR : ℕ, N ≤ 8 ∧ eL ≤ 1 ∧ eR ≤ 1 ∧ gL ≤ 1 ∧ gR ≤ 1 ∧
    g.boundaries+eL+eR ≤ N ∧ N ≤ 6+gL+gR ∧
    CellCap (V.rotate i) g.leftArm (2+eL) ∧ CellCap (V.rotate i) g.rightArm (2+eR) ∧
    ((V.rotate i) <:+: g.leftArm → (V.rotate i) <:+: g.rightArm →
      CellCap (V.rotate i) g.leftArm (2+eL-gL) ∧ CellCap (V.rotate i) g.rightArm (2+eR-gR))

theorem passing_count {C : RankCtx α} {V L R : List α} (g : GridRow C V L R) {i : ℕ}
    (p : Passes C (V.rotate i)) (caps : ArmBounds g i) : False := by
  obtain ⟨N,eL,eR,gL,gR,hn,_,_,gl,gr,nb,price,hl,hr,both⟩ := caps.bounds
  by_cases left : (V.rotate i) <:+: g.leftArm
  · by_cases right : (V.rotate i) <:+: g.rightArm
    · obtain ⟨lb,rb⟩ := both left right
      have := row_count g p lb rb
      omega
    · have zero : CellCap (V.rotate i) g.rightArm 0 := by simpa [CellCap,GapMid.pw] using right
      have := row_count g p hl zero
      omega
  · have zero : CellCap (V.rotate i) g.leftArm 0 := by simpa [CellCap,GapMid.pw] using left
    have := row_count g p zero hr
    omega

def Short26 (C : RankCtx α) (V : List α) : Prop :=
  ∀ W, FracPower V W → S47.Short C 26 W

variable {m n : ℕ}

def Guarded {k : ℕ} (T : TowerFull m n 12 0 (k : ℕ∞)) (A' E B' X L M : Wd m) : Prop :=
  ∃ s₀ s₃ pp qq S₀ S₁, Align.StretchE T (tieCR T) X L M (Cw T (T.dec k) A' E B')
    s₀ s₃ pp qq S₀ S₁ ∧ CoreWide.RightS T X L M pp qq

theorem guarded_anchor {k : ℕ} (T : TowerFull m n 12 0 (k : ℕ∞)) (hn : 449 ≤ n)
    {A B A' E B' V a₀ a₁ G pre suf X L M R : Wd m} {kr mm : ℕ}
    (h : Pre T (tieCR T) (T.dec k) A B A' E B' V a₀ a₁ G kr mm 12 pre suf)
    (a : Anchor12 T A' E B' X L M R) : Guarded T A' E B' X L M := by
  obtain ⟨inst,nr,mark,word,nolong⟩ := h
  obtain ⟨s₀,s₃,_,_,pp,qq,S₀,S₁,_,_,_,_,_,_,_,_,right,st⟩ :=
    CoreWider.cWider_stretchBounds_holds T (tieCR T) (T.dec k) (CoreBroad.altLeftSides m n 12)
      (κ := (n:ℚ)-137) (by decide) (by omega) (by norm_num)
      A B A' E B' V a₀ a₁ G kr mm 12 pre suf X L M R inst nr mark word (by decide)
      a.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.1 (noRemHitW_of_noLong T (tieCR T) nolong)
  exact ⟨s₀,s₃,pp,qq,S₀,S₁,st,right⟩

def LongGrid (m n : ℕ) : Prop :=
  ∀ k (s : Final5.Stage3 m n 12 (k+1+1)) {A B A' E B' V a₀ a₁ G pre suf X L M R : Wd m} {kr mm},
    Pre s.val (tieCR s.val) (s.val.dec (k+1+1)) A B A' E B' V a₀ a₁ G kr mm 12 pre suf →
    ProdInst s.val (s.val.dec (k+1+1)) A' E B' → Anchor12 s.val A' E B' X L M R →
    Guarded s.val A' E B' X L M → ¬ Short26 (ctxR s.val) V →
    ∃ (i : ℕ) (g : GridRow (ctxR s.val) V L R), Passes (ctxR s.val) (V.rotate i) ∧
      g.boundaries ≤ 8 ∧ CellCap (V.rotate i) g.leftArm 1 ∧ CellCap (V.rotate i) g.rightArm 1

def ShortGrid (m n : ℕ) : Prop :=
  ∀ k (s : Final5.Stage3 m n 12 (k+1+1)) {A B A' E B' V a₀ a₁ G pre suf X L M R : Wd m} {kr mm},
    Pre s.val (tieCR s.val) (s.val.dec (k+1+1)) A B A' E B' V a₀ a₁ G kr mm 12 pre suf →
    ProdInst s.val (s.val.dec (k+1+1)) A' E B' → Anchor12 s.val A' E B' X L M R →
    Guarded s.val A' E B' X L M → Short26 (ctxR s.val) V →
    ∀ i, Passes (ctxR s.val) (V.rotate i) → ∃ g : GridRow (ctxR s.val) V L R, ArmBounds g i

theorem thickProduct_of_grids (odd : n%2=1) (hn : 449 ≤ n)
    (longGrid : LongGrid m n) (shortGrid : ShortGrid m n) : ThickProduct m n 12 := by
  intro k s A B A' E B' V a₀ a₁ G pre suf kr mm _ _ _ _ _ _ _ _ _ _ win thick
  have h := win.1
  obtain ⟨X,L,M,R,anchor⟩ := product_anchor s.val s.property.1 odd hn h.1 win.2.1
  have guard := guarded_anchor s.val hn h anchor
  by_cases short : Short26 (ctxR s.val) V
  · obtain ⟨i,p⟩ := thick_passing s.val hn h.2.1 h.2.2.1 thick
    obtain ⟨g,caps⟩ := shortGrid k s h win.2.1 anchor guard short i p
    exact passing_count g p caps
  · obtain ⟨i,g,p,b,hl,hr⟩ := longGrid k s h win.2.1 anchor guard short
    have := row_count g p hl hr
    omega

end BurnsideOdd.Sp12X
