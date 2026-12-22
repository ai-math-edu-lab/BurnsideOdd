import BurnsideOdd.LemH12XG

namespace BurnsideOdd.CountBounds

open RankCtx Ind S71 S71b S71c S71d L510 GapMid

private def meet (x y a b : ℕ) := min y b - max x a

private theorem cut {x y a b c : ℕ} (ab : a ≤ b) (bc : b ≤ c) :
    meet x y a c = meet x y a b + meet x y b c := by unfold meet; omega

private theorem no_hidden_pair {p a b c d e x y z t : ℕ} (ab : a≤b) (bc : b≤c)
    (cd : c≤d) (de : d≤e) (shape : b=c ∨ d=e)
    (ord : x<z) (overlap : y<z+p) (long₁ : x+74*p<y) (long₂ : z+74*p<t)
    (free : ∀ i j, (i=x ∧ j=y) ∨ (i=z ∧ j=t) →
      meet i j a b < 10*p ∧ meet i j b c < 10*p ∧ meet i j d e < 10*p)
    (core : ∀ i j, (i=x ∧ j=y) ∨ (i=z ∧ j=t) →
      11*p ≤ meet i j c d → i≤c ∧ d≤j) :
    x+53*p≤a ∨ e+53*p≤t := by
  by_contra! hidden
  have f := free x y (Or.inl ⟨rfl,rfl⟩)
  have g := free z t (Or.inr ⟨rfl,rfl⟩)
  have h := core x y (Or.inl ⟨rfl,rfl⟩)
  have k := core z t (Or.inr ⟨rfl,rfl⟩)
  have deep₁ : 21*p < meet x y a e := by unfold meet; omega
  have deep₂ : 21*p < meet z t a e := by unfold meet; omega
  have sum (i j : ℕ) : meet i j a e =
      meet i j a b + meet i j b c + meet i j c d + meet i j d e := by
    rw [cut (x:=i) (y:=j) (ab.trans (bc.trans cd)) de,
        cut (x:=i) (y:=j) (ab.trans bc) cd, cut (x:=i) (y:=j) ab bc]
  rw [sum] at deep₁ deep₂
  rcases shape with rfl | rfl
  · have v (i j : ℕ) : meet i j b b=0 := by unfold meet; omega
    rw [v] at deep₁ deep₂
    by_cases small : meet x y b d ≤ p
    · omega
    have small₂ : p < meet z t b d := by omega
    have partial₁ : meet x y b d < 11*p := by
      by_contra! n; obtain ⟨_,le⟩ := h n; unfold meet at small₂; omega
    have partial₂ : meet z t b d < 11*p := by
      by_contra! n; obtain ⟨le,_⟩ := k n; unfold meet at small; omega
    have crosses₁ : 0 < meet x y d e := by omega
    have crosses₂ : 0 < meet z t a b := by omega
    unfold meet at crosses₁ crosses₂ small
    omega
  · have v (i j : ℕ) : meet i j d d=0 := by unfold meet; omega
    rw [v] at deep₁ deep₂
    have into₁ : p < meet x y c d := by omega
    have beyond : c+p < y := by unfold meet at into₁; omega
    have after : c < z := by omega
    have zero₁ : meet z t a b=0 := by unfold meet; omega
    have zero₂ : meet z t b c=0 := by unfold meet; omega
    obtain ⟨le,_⟩ := k (by omega)
    omega

variable {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞))

local notation "C" => RankR.ctxR T

private theorem piece_bound (ax : (C).Axioms) {W P D S w a : Wd m} {i : ℕ}
    (o : OccAt C 53 W i w) (ha : a∈(C).Root) (fw : FracPower a w)
    (split : W=P++D++S) (short : S47.Short C 10 D) :
    meet i (i+w.length) P.length (P.length+D.length) < 10*a.length := by
  let j := max i P.length
  let t := meet i (i+w.length) P.length (P.length+D.length)
  by_cases nz : 0<t
  · have fits : j+t≤min (i+w.length) (P.length+D.length) := by dsimp [j,t,meet] at *; omega
    obtain ⟨Q,R,ow,rfl⟩ := o
    have subD := TurnProp.win_in split (i:=j) (L:=t) (show P.length≤j by dsimp [j]; omega) (by omega)
    have subW := TurnProp.win_in ow.1 (i:=j) (L:=t) (show Q.length≤j by dsimp [j]; omega) (by omega)
    have len := win_length (W:=W) (j:=j) (L:=t) (show j+t≤W.length by rw [split]; simp; omega)
    simpa [len] using short a ha _ subD (S71.fracPower_infix fw subW)
  · have p := (ax.root_primitive a ha).length_pos
    change t < 10*a.length
    omega

theorem structured_pair (ax : (C).Axioms) {W L M R u w a b : Wd m} {i j : ℕ}
    (eqW : W=L++M++R) (form : P719a.MidForm C M)
    (oi : OccAt C 53 W i u) (oj : OccAt C 53 W j w) (ord : i<j)
    (ha : a∈(C).Root) (hb : b∈(C).Root) (fu : FracPower a u) (fw : FracPower b w)
    (same : b.length=a.length) (lu : 74*a.length<u.length) (lw : 74*b.length<w.length) :
    i+53*a.length≤L.length ∨ L.length+M.length+53*b.length≤j+w.length := by
  have ov := oi.overlap_sameRoot ax oj ord ha fu fw same
  obtain ⟨D,F,rho,G,r,rfl,shape,hD,hF,hG,hr,powr⟩ := form
  let A := L.length
  let B := A+D.length
  let K := B+F.length
  let Q := K+rho.length
  let E := Q+G.length
  have fD : W=L++D++(F++rho++G++R) := by simpa [List.append_assoc] using eqW
  have fF : W=(L++D)++F++(rho++G++R) := by simpa [List.append_assoc] using eqW
  have fG : W=(L++D++F++rho)++G++R := by simpa [List.append_assoc] using eqW
  have fK : W=(L++D++F)++rho++(G++R) := by simpa [List.append_assoc] using eqW
  have sides {q : ℕ} {z s : Wd m} (o : OccAt C 53 W q z) (hs : s∈(C).Root) (fr : FracPower s z) :
      meet q (q+z.length) A B < 10*s.length ∧ meet q (q+z.length) B K < 10*s.length ∧
      meet q (q+z.length) Q E < 10*s.length := by
    have bound := fun (D : Wd m) (hd : P719a.SideBitC C D) =>
      FinWide.sideBit_short ax (by change 1 ≤ 10; decide) le_rfl hd
    exact ⟨piece_bound T ax o hs fr fD (bound _ hD),
      by simpa [A,B,K,List.length_append] using piece_bound T ax o hs fr fF (bound _ hF),
      by simpa [A,B,K,Q,E,List.length_append,Nat.add_assoc] using piece_bound T ax o hs fr fG (bound _ hG)⟩
  have cover {q : ℕ} {z s : Wd m} (o : OccAt C 53 W q z) (hs : s∈(C).Root) (fr : FracPower s z)
      (big : 11*s.length≤meet q (q+z.length) K Q) : q≤K ∧ Q≤q+z.length := by
    have pos := (ax.root_primitive s hs).length_pos
    have pk : (L++D++F).length=K := by simp [A,B,K,Nat.add_assoc]
    have endQ : (L++D++F).length+rho.length=Q := by rw [pk]
    unfold meet at big
    have eq := P719C.cover_rho ax fK hr powr o hs fr (i:=max q K) (le_max_left _ _)
      (by rw [pk]; omega) (by change max q K+11*s.length≤q+z.length; omega)
      (by rw [endQ]; change max q K+11*s.length≤Q; omega)
    rwa [pk] at eq
  have ans := no_hidden_pair (p:=a.length) (a:=A) (b:=B) (c:=K) (d:=Q) (e:=E)
    (x:=i) (y:=i+u.length) (z:=j) (t:=j+w.length)
    (by dsimp [B]; omega) (by dsimp [K]; omega) (by dsimp [Q]; omega) (by dsimp [E]; omega)
    (by rcases shape with h|h
        · left; simp [K,h]
        · right; simp [E,h])
    ord ov (by omega) (by omega)
    (by intro x y pair; rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact sides oi ha fu
        · simpa only [same] using sides oj hb fw)
    (by intro x y pair; rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact cover oi ha fu
        · simpa only [same] using cover oj hb fw)
  simpa only [A,B,K,Q,E,List.length_append,same,Nat.add_assoc] using ans

theorem free_pair (ax : (C).Axioms) {W L M R u w a b : Wd m} {i j : ℕ}
    (eqW : W=L++M++R) (free : S47.Free C 10 M)
    (oi : OccAt C 53 W i u) (oj : OccAt C 53 W j w) (ord : i<j)
    (ha : a∈(C).Root) (fu : FracPower a u) (fw : FracPower b w)
    (same : b.length=a.length) (lu : 74*a.length<u.length) (lw : 74*b.length<w.length) :
    i+53*a.length≤L.length ∨ L.length+M.length+53*b.length≤j+w.length := by
  have ov := oi.overlap_sameRoot ax oj ord ha fu fw same
  have bd := piece_bound T ax oi ha fu eqW ((S47.free_iff_short ax 10 M).mp free)
  unfold meet at bd
  omega

end BurnsideOdd.CountBounds
