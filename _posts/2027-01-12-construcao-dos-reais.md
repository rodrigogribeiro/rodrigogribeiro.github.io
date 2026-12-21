---
layout: post
lang: pt-BR
alt_url: /blog/2027/constructing-the-reals/
permalink: /pt/blog/2027/construcao-dos-reais/
title: "Construindo os conjuntos numéricos em Agda, parte 3: os números reais"
description: "Os números reais como cortes de Dedekind de racionais: ordem, adição, multiplicação, completude, √2, expansões decimais e não enumerabilidade, formalizados em Agda, com a lógica clássica isolada num único postulado."
date: 2027-01-12
tags: [Agda, formalização, conjuntos numéricos, números reais]
render_with_liquid: false
related_posts: false
toc:
  sidebar: left
---

<style>
  /* Rouge has no Agda lexer; the Haskell one is close, but flags Unicode as errors. */
  .language-haskell .err { color: inherit; background: none; border: 0; }
</style>

Este é o terceiro post da série sobre a construção dos conjuntos numéricos em Agda, seguindo o livro
_A Construção dos Números_, de Jamil Ferreira. O
[primeiro post](/pt/blog/2026/construcao-dos-inteiros/) construiu ℤ a partir de pares de naturais,
e o [segundo](/pt/blog/2026/construcao-dos-racionais/) construiu ℚ a partir de pares de inteiros.
As duas foram construções _algébricas_: acrescentamos soluções de equações. Os números reais são
diferentes. Eles são acrescentados para preencher os **buracos** de ℚ (não há racional cujo quadrado seja 2), e a construção trata, de modo essencial, de **conjuntos** de racionais.

Todo o código abaixo foi copiado literalmente da formalização (Agda 2.7.0.1, biblioteca padrão
2.2), disponível, com um `flake.nix`, na pasta
[`assets/code/number-constructions`](https://github.com/rodrigogribeiro/rodrigogribeiro.github.io/tree/master/assets/code/number-constructions)
do repositório deste site.

## Cortes de Dedekind

A ideia de Dedekind é identificar um número real com o conjunto dos racionais **abaixo** dele.
Que conjuntos de racionais surgem assim? Exatamente os que são não vazios, diferentes de ℚ,
fechados para baixo e sem elemento máximo. Um conjunto assim é chamado de **corte de Dedekind**
(inferior):

```haskell
record ℝ : Set₁ where
  constructor cut
  field
    L         : ℚ → Set                                 -- the lower part
    L-resp    : ∀ {p q} → p ≈q q → L p → L q             -- a set of classes
    inhabited : ∃[ p ] L p                               -- not empty
    bounded   : ∃[ q ] (¬ L q)                           -- not all of ℚ
    down      : ∀ {p q} → L q → p <q q → L p             -- closed downwards
    rounded   : ∀ {p} → L p → ∃[ q ] (p <q q × L q)      -- no largest element
open ℝ public
```

Observe o tipo `Set₁`: um corte é um _predicado_ sobre ℚ, uma função `ℚ → Set`, então o tipo de
todos os cortes é "maior" que os tipos dos capítulos anteriores. Isso terá consequências adiante.

Cada racional $$q$$ dá um corte, $$\{p \mid p < q\}$$; que o resultado não tenha elemento máximo
é exatamente a densidade de ℚ, do post anterior:

```haskell
-- The embedding of ℚ: the cut of the rationals smaller than q.
ι : ℚ → ℝ
ι q = record
  { L         = λ p → p <q q
  ; L-resp    = λ p≈p′ p<q → Q.<-resp-≈ p≈p′ Q.≈-refl p<q
  ; inhabited = q -q 1ℚ , Q.below q
  ; bounded   = q , Q.<-irrefl
  ; down      = λ q′<q p<q′ → Q.<-trans p<q′ q′<q
  ; rounded   = λ {p} p<q → Q.mid p q , Q.density p<q
  }
```

Mas há cortes que não vêm de nenhum racional. O mais conhecido é

$$
\sqrt{2} = \{\, p \in \mathbb{Q} \mid p < 0 \ \text{ ou } \ p^2 < 2 \,\}.
$$

Voltaremos a ele depois de construir a aritmética.

## A ordem, e a primeira aparição da lógica clássica

A ordem dos cortes é a inclusão, e dois cortes são iguais quando cada um contém o outro. Um real é
estritamente menor que outro quando algum racional os separa:

```haskell
record _≤_ (x y : ℝ) : Set where
  constructor ≤ʳ
  field
    ⊆ : ∀ {p} → L x p → L y p
open _≤_ public

record _≃_ (x y : ℝ) : Set where
  constructor ≃ʳ
  field
    ≤₁ : x ≤ y
    ≤₂ : y ≤ x
open _≃_ public

-- x < y when some rational lies in y but not in x.
record _<_ (x y : ℝ) : Set where
  constructor <ʳ
  field
    witness : ℚ
    ∉x      : ¬ L x witness
    ∈y      : L y witness
open _<_ public
```

Essa ordem é **total**? Dados cortes $$x$$ e $$y$$, ou $$x \subseteq y$$, ou algum $$p \in x$$
não está em $$y$$; no segundo caso, todo elemento de $$y$$ está abaixo de $$p$$, e portanto
$$y \subseteq x$$. O argumento é simples, mas começa com "ou … ou …" sobre uma proposição
arbitrária, que é a **lei do terceiro excluído**. Construtivamente, ele não é demonstrável:
decidir se $$x \le y$$ para dois reais arbitrários exigiria inspecionar infinitos racionais.

A formalização torna isso explícito. Os capítulos 1 a 4 são verificados com a opção `--safe` do
Agda, que proíbe postulados. O terceiro excluído é postulado num único módulo, `Classical`, usado
apenas a partir do capítulo 5:

```haskell
postulate
  excluded-middle : ∀ {ℓ} (A : Set ℓ) → A ⊎ ¬ A
```

e a totalidade da ordem o usa duas vezes:

```haskell
-- Any two cuts are comparable (this uses excluded middle).
≤-total : ∀ x y → x ≤ y ⊎ y ≤ x
≤-total x y with excluded-middle (x ≤ y)
... | inj₁ x≤y = inj₁ x≤y
... | inj₂ ¬x≤y with excluded-middle (∃[ p ] (L x p × ¬ L y p))
...   | inj₂ ¬∃ = ⊥-elim (¬x≤y (≤ʳ λ {p} p∈x → ¬¬-elim λ p∉y → ¬∃ (p , p∈x , p∉y)))
...   | inj₁ (p , p∈x , p∉y) = inj₂ (≤ʳ λ {q} q∈y → down x p∈x (below y q∈y p∉y))
```

## Adição e inverso aditivo

A soma de dois cortes é o conjunto dos racionais abaixo de algum $$a + b$$, com $$a \in x$$ e
$$b \in y$$. Cada uma das quatro condições de corte precisa ser verificada, e cada uma usa uma das
propriedades de ℚ provadas no post anterior:

```haskell
-- Addition of cuts:  x + y = { p | p < a + b for some a ∈ x, b ∈ y }.

infixl 6 _+_

_+_ : ℝ → ℝ → ℝ
x + y = record
  { L         = λ p → Σ[ a ∈ ℚ ] Σ[ b ∈ ℚ ] (L x a × L y b × p <q a +q b)
  ; L-resp    = λ { p≈p′ (a , b , a∈x , b∈y , p<ab) → a , b , a∈x , b∈y , Q.<-resp-≈ p≈p′ Q.≈-refl p<ab }
  ; inhabited = let (a , a∈x) = inhabited x ; (b , b∈y) = inhabited y
                in (a +q b) -q 1ℚ , a , b , a∈x , b∈y , Q.below (a +q b)
  ; bounded   = let (a′ , a′∉x) = bounded x ; (b′ , b′∉y) = bounded y
                in a′ +q b′ , λ { (a , b , a∈x , b∈y , lt) →
                     Q.<-irrefl (Q.<-trans lt (+-mono-< (below x a∈x a′∉x) (below y b∈y b′∉y))) }
  ; down      = λ { (a , b , a∈x , b∈y , q<ab) p<q → a , b , a∈x , b∈y , Q.<-trans p<q q<ab }
  ; rounded   = λ { {p} (a , b , a∈x , b∈y , p<ab) →
                     Q.mid p (a +q b) , proj₁ (Q.density p<ab) , a , b , a∈x , b∈y , proj₂ (Q.density p<ab) }
  }
```

O inverso aditivo é mais sutil. O candidato ingênuo $$\{-q \mid q \notin x\}$$ falha quando $$x$$
é racional: para $$x = \iota\,0$$ ele contém $$0$$, o elemento máximo de um conjunto que não
deveria ter nenhum. A correção é manter uma folga positiva $$r$$:

```haskell
-_ : ℝ → ℝ
- x = record
  { L         = λ p → Σ[ r ∈ ℚ ] (0ℚ <q r × ¬ L x (-q p -q r))
  ; L-resp    = λ { {p} {p′} p≈p′ (r , 0<r , ∉) → r , 0<r ,
                    λ ∈ → ∉ (L-resp x (cong-sub p≈p′ r) ∈) }
  ; inhabited = let (s , s∉x) = bounded x in
                -q s -q 1ℚ , 1ℚ , Q.0<1 , λ ∈ → s∉x (L-resp x (neg-subq s 1ℚ) ∈)
  ; bounded   = let (a , a∈x) = inhabited x in
                -q a , λ { (r , 0<r , ∉) → ∉ (down x a∈x (lemma a r 0<r)) }
  ; down      = λ { {p} {q} (r , 0<r , ∉) p<q → r , 0<r ,
                    λ ∈ → ∉ (down x ∈ (step p<q r)) }
  ; rounded   = λ { {p} (r , 0<r , ∉) → p +q half r , Q.<+pos (Q.half-pos 0<r) p , half r , Q.half-pos 0<r ,
                    λ ∈ → ∉ (L-resp x (shift p r) ∈) }
  }
```

Provar $$x + (-x) = 0$$ exige mais um ingrediente: que possamos encontrar elementos de $$x$$
arbitrariamente próximos de sua "fronteira". É aqui que entra a **propriedade arquimediana** de ℚ:
dando passos de tamanho $$w$$ a partir de um elemento de $$x$$, algum passo precisa sair de $$x$$,
e a boa ordenação de ℕ encontra o primeiro:

```haskell
approx : ∀ x {w} → 0ℚ <q w → Σ[ a ∈ ℚ ] (L x a × ¬ L x (a +q w))
```

## Multiplicação

Para cortes positivos, o produto é definido como a soma (com produtos de elementos não negativos).
A dificuldade é o sinal: para números negativos, "os racionais abaixo de $$a \cdot b$$" não é o
conjunto certo. Os livros costumam definir o produto por casos sobre os sinais dos fatores e depois
provar cada lei em cada combinação de casos: uma explosão de casos tediosa no papel e penosa num
assistente de provas.

A formalização evita isso. Escreva todo real como diferença de dois reais não negativos,
$$x = x^+ - x^-$$, em que $$x^+ = \max(x, 0)$$ e $$x^- = \max(-x, 0)$$. Então use o produto
$$\odot$$ de cortes não negativos na expansão de $$(x^+ - x^-)(y^+ - y^-)$$:

```haskell
-- The expansion of (a − b)·(c − d) for non-negative a, b, c, d:
--
--   F a b c d = (a ⊙ c + b ⊙ d) − (a ⊙ d + b ⊙ c),
--
-- and x · y = F x⁺ x⁻ y⁺ y⁻.

opaque
  F : ℝ → ℝ → ℝ → ℝ → ℝ
  F a b c d = (a ⊙ c + b ⊙ d) + - (a ⊙ d + b ⊙ c)

  F-def : ∀ a b c d → F a b c d ≃ (a ⊙ c + b ⊙ d) + - (a ⊙ d + b ⊙ c)
  F-def a b c d = ≃-refl

infixl 7 _*_

_*_ : ℝ → ℝ → ℝ
x * y = F (x ⁺) (x ⁻) (y ⁺) (y ⁻)
```

O lema-chave diz que o resultado não depende de como os fatores são escritos como diferenças:

```haskell
*-rep : ∀ {x y a b c d} → 0ℝ ≤ a → 0ℝ ≤ b → 0ℝ ≤ c → 0ℝ ≤ d →
        x ≃ a + - b → y ≃ c + - d → x * y ≃ F a b c d
```

Com ele, toda lei de corpo decorre das leis de $$\odot$$ sobre reais não negativos e da estrutura
de grupo da adição, **sem nenhuma análise de casos sobre sinais**. A associatividade, por exemplo:
decompomos $$x = a - b$$, $$y = c - d$$, $$z = e - f$$, aplicamos `*-rep` aos dois lados e
comparamos duas somas de oito produtos de reais não negativos.

O inverso de um real positivo é, de novo, um conjunto de racionais: os que estão abaixo de
$$1/s$$ para algum $$s$$ acima de $$x$$:

```haskell
-- The inverse of a positive real (Rudin):
--
--   x⁻¹ = { p | p·s < 1 for some rational s > 0 with s ∉ x },
--
-- i.e. the rationals below 1/s for some s above x.

record Recip (x : ℝ) (p : ℚ) : Set where
  constructor recip
  field
    s    : ℚ
    s>0  : 0ℚ <q s
    s∉x  : ¬ L x s
    ps<1 : p *q s <q 1ℚ
```

e, para $$x < 0$$, o inverso é $$-(-x)^{-1}$$. O resultado é o enunciado que buscávamos:
**ℝ é um corpo ordenado**, uma instância do mesmo registro que, no post anterior, descrevia ℚ:

```haskell
ℝ-isOrderedField : Q.IsOrderedField _≃_ _≤_ _+_ _*_ -_ 0ℝ 1ℝ
ℝ-isOrderedField = record
  { isEquivalence = record { refl~ = ≃-refl ; sym~ = ≃-sym ; trans~ = ≃-trans }
  ; +-congᶠ = +-cong ; *-congᶠ = *-cong ; -‿congᶠ = -‿cong
  ; +-assocᶠ = +-assoc ; +-commᶠ = +-comm ; +-identityˡᶠ = +-identityˡ ; +-inverseˡᶠ = +-inverseˡ
  ; *-assocᶠ = *-assoc ; *-commᶠ = *-comm ; *-identityˡᶠ = *-identityˡ ; distribˡᶠ = *-distribˡ-+
  ; 0≉1ᶠ = 0≄1
  ; *-inverseᶠ = *-inverse
  ; ≤-resp-≈ᶠ = ≤-resp-≃ ; ≤-reflᶠ = ≤-refl ; ≤-transᶠ = ≤-trans ; ≤-antisymᶠ = ≤-antisym
  ; ≤-totalᶠ = ≤-total ; +-mono-≤ᶠ = λ z x≤y → +-monoˡ-≤ z x≤y ; *-nonnegᶠ = *-nonneg }
```

### Uma nota de engenharia

O Agda representa um corte como um registro de funções e provas, e `_+_` computa para um registro
assim. Quando o verificador precisa resolver uma equação como `?x + ?y = a + (b + c)`, ele pode
desdobrar os dois lados em registros e compará-los campo a campo, o que, para cortes construídos a
partir de outros cortes, é extremamente lento. Alguns lemas sobre a multiplicação levavam mais de
100 segundos. A opção `--lossy-unification` faz o Agda resolver essas equações casando os
argumentos, e os trouxe para menos de 3 segundos. Uma lição relacionada: nunca deixe o Agda
comparar `ι p` com `ι q` para `p` e `q` sintaticamente diferentes, mesmo quando são iguais por
computação. Como ℚ é um registro, o Agda desdobra os dois cortes e normaliza seus campos de prova.
Os lemas são enunciados em termos de pertinência.

## Completude

O que faltava a ℚ é a **propriedade do supremo**: todo conjunto não vazio de reais limitado
superiormente tem um menor limitante superior. Com cortes, o supremo é simplesmente a **união**:

```haskell
UpperBound : SetOfReals ℓ → ℝ → Set (lsuc 0ℓ Level.⊔ ℓ)
UpperBound S u = ∀ x → S x → x ≤ u

BoundedAbove : SetOfReals ℓ → Set (lsuc 0ℓ Level.⊔ ℓ)
BoundedAbove S = ∃[ u ] UpperBound S u

NonEmpty : SetOfReals ℓ → Set (lsuc 0ℓ Level.⊔ ℓ)
NonEmpty S = ∃[ x ] S x

-- (No compatibility of S with ≃ is needed for the construction.)
--
-- The supremum of S is the union of the lower parts of its elements:
--   sup S = { p | p ∈ x for some x ∈ S }.
-- Non-emptiness of S makes it inhabited, an upper bound makes it bounded,
-- and it is closed downwards and has no largest element because every
-- lower part has these properties.
sup : (S : SetOfReals ℓ) → NonEmpty S → BoundedAbove S → ℝ
sup S (x₀ , x₀∈S) (u , u-ub) = record
  { L         = λ p → ∥ Σ[ x ∈ ℝ ] (S x × L x p) ∥
  ; L-resp    = λ p≈q h → let (x , x∈S , p∈x) = unsquash h in ∣ x , x∈S , L-resp x p≈q p∈x ∣
  ; inhabited = let (p , p∈x₀) = inhabited x₀ in p , ∣ x₀ , x₀∈S , p∈x₀ ∣
  ; bounded   = let (q , q∉u) = bounded u in
                q , λ h → let (x , x∈S , q∈x) = unsquash h in q∉u (⊆ (u-ub x x∈S) q∈x)
  ; down      = λ h p<q → let (x , x∈S , q∈x) = unsquash h in ∣ x , x∈S , down x q∈x p<q ∣
  ; rounded   = λ h → let (x , x∈S , p∈x) = unsquash h
                          (q , p<q , q∈x) = rounded x p∈x
                      in q , p<q , ∣ x , x∈S , q∈x ∣
  }

module _ (S : SetOfReals ℓ) (ne : NonEmpty S) (bd : BoundedAbove S) where

  -- sup S is an upper bound of S …
  sup-upper : UpperBound S (sup S ne bd)
  sup-upper x x∈S = ≤ʳ λ p∈x → ∣ x , x∈S , p∈x ∣

  -- … and it is the least one.
  sup-least : ∀ u → UpperBound S u → sup S ne bd ≤ u
  sup-least u u-ub = ≤ʳ λ h → let (x , x∈S , p∈x) = unsquash h in ⊆ (u-ub x x∈S) p∈x
```

Há um ponto sutil escondido em `∥ … ∥`. A parte inferior de um corte precisa ser um predicado
`ℚ → Set`, mas "algum $$x \in S$$ contém $$p$$" quantifica sobre ℝ, que vive em `Set₁`, e portanto
a proposição é grande demais. Na teoria dos conjuntos esse problema não aparece, mas na teoria de
tipos o tamanho de uma proposição importa. O terceiro excluído o resolve: toda proposição é
verdadeira ou falsa, então pode ser trocada pela proposição pequena `⊤` ou `⊥`. Essa é uma forma
de **redimensionamento proposicional** (_propositional resizing_):

```haskell
-- The small copy of a proposition, and the two directions of the
-- equivalence with the original.
∥_∥ : ∀ {ℓ} → Set ℓ → Set
∥ A ∥ = ⟦ excluded-middle A ⟧

∣_∣ : ∀ {ℓ} {A : Set ℓ} → A → ∥ A ∥
∣_∣ {A = A} = in′ (excluded-middle A)

unsquash : ∀ {ℓ} {A : Set ℓ} → ∥ A ∥ → A
unsquash {A = A} = out′ (excluded-middle A)
```

A propriedade arquimediana de ℝ decorre diretamente da de ℚ: um racional fora do corte o limita, e
algum número natural é maior que esse racional.

```haskell
archimedean : ∀ x → ∃[ n ] (x < ι (↑ (⁺ n)))
archimedean x = n , <ʳ q q∉x q<n
  where
    q : ℚ
    q = proj₁ (bounded x)
    q∉x : ¬ L x q
    q∉x = proj₂ (bounded x)
    n : ℕ
    n = proj₁ (Q.archimedean q)
    q<n : q <q ↑ (⁺ n)
    q<n = proj₂ (Q.archimedean q)
```

## √2

A irracionalidade de $$\sqrt{2}$$ é provada, em ℕ, por descida infinita: se $$m^2 = 2n^2$$, então
$$m$$ é par, $$m = 2k$$, logo $$n^2 = 2k^2$$ e $$n$$ também é par, e assim por diante. Formalizamos isso como indução forte sobre $$n$$:

```haskell
√2-irrational : ¬ (Σ[ q ∈ ℚ ] (q *q q ≈q two))
```

O corte $$\sqrt{2}$$ em si exige uma conta explícita: para mostrar que ele não tem elemento
máximo, a partir de $$p \ge 0$$ com $$p^2 < 2$$ subimos para $$p + h$$, com
$$h = (2 - p^2)/(2p + 2)$$, e verificamos que $$(p + h)^2 < 2$$:

```haskell
√2-L : ℚ → Set
√2-L p = p <q 0ℚ ⊎ p *q p <q two
```

```haskell
√2 : ℝ
√2 = record
  { L         = √2-L
  ; L-resp    = √2-resp
  ; inhabited = 0ℚ -q 1ℚ , inj₁ (Q.below 0ℚ)
  ; bounded   = two , 2∉√2
  ; down      = √2-down
  ; rounded   = √2-rounded
  }
```

Por fim, $$\sqrt{2}$$ é um número real que não é a imagem de nenhum racional:

```haskell
√2-not-rational : ∀ q → ¬ (√2 ≃ ι q)
```

## Expansões decimais

A seção 5.3 do livro mostra que todo número real tem uma expansão decimal. Para $$0 \le x < 1$$, a
formalização escolhe os dígitos de forma gulosa: o $$n$$-ésimo dígito é o maior $$j \le 9$$ tal
que o truncamento até ali, mais $$j \cdot 10^{-(n+1)}$$, ainda é no máximo $$x$$ (uma escolha que
exige, mais uma vez, o terceiro excluído). Então cada truncamento aproxima $$x$$ por baixo a menos
de $$10^{-n}$$, e $$x$$ é o supremo de seus truncamentos:

```haskell
trunc-≤ : ∀ n → ι (trunc n) ≤ x
```

```haskell
<-trunc+ : ∀ n → x < ι (trunc n +q 10⁻ n)
```

```haskell
x≃sup : x ≃ sup Truncations truncations-nonempty truncations-bounded
```

Reciprocamente, toda sequência de dígitos define um número real, o supremo de seus truncamentos.

## ℝ não é enumerável

No primeiro post vimos que ℤ e ℚ (e até, no capítulo 6, os números algébricos) são enumeráveis.
ℝ não é. A prova é o argumento dos intervalos encaixados de Cantor:

```haskell
-- Cantor's nested-interval argument.  Given any list y₀, y₁, y₂, … of
-- reals, we build a decreasing sequence of rational intervals
-- [a₀, b₀] ⊇ [a₁, b₁] ⊇ … such that yₙ lies strictly outside
-- [aₙ₊₁, bₙ₊₁].  The real number d = sup {aₙ} lies in every interval,
-- hence differs from every yₙ.
--
-- To go from [a, b] to the next interval, split it at two interior
-- points a < t₁ < t₂ < b.  If t₁ < y, keep [a, t₁] (which lies below y);
-- otherwise y ≤ t₁ and we keep [t₂, b] (which lies above y).  Deciding
-- t₁ < y needs excluded middle.  Keeping a gap between t₁ and t₂ makes y
-- lie *strictly* outside the new interval in both cases.
```

```haskell
ℝ-uncountable : ¬ Z.Countable ℝ-setoid
```

Combinado com o capítulo 6, em que os números complexos são construídos sobre qualquer corpo ordenado e se mostra que os números algébricos são enumeráveis, isso dá a existência de números
reais **transcendentes**, sem exibir nenhum:

```haskell
-- 6.2  No order makes ℂ an ordered field.
ℂ-is-not-orderable : (_≤ᶜ_ : ℂ → ℂ → Set) → ¬ IsOrderedField _≈ᶜ_ _≤ᶜ_ _+ᶜ_ _*ᶜ_ -ᶜ_ 0ᶜ 1ᶜ
ℂ-is-not-orderable = ℂ-not-orderable ℝ-isOrderedField

-- 6.3  The algebraic reals form a countable set; since ℝ is not
-- countable (Section 5.4), there are transcendental real numbers.
module RealAlgebraic = OrderedAlgebraic ℝ-isOrderedField

algebraic-reals-countable : Countable RealAlgebraic.𝔸-setoid
algebraic-reals-countable = RealAlgebraic.algebraic-countable

transcendental-reals-exist : ∃[ x ] RealAlgebraic.Transcendental x
transcendental-reals-exist = RealAlgebraic.transcendentals-exist R.ℝ-uncountable
```

## A Hipótese do Contínuo

Mostramos que ℝ é maior que ℕ. Existe um conjunto de tamanho intermediário? A **Hipótese do
Contínuo** diz que não. Na formalização, ela é apenas um tipo:

```haskell
-- (Countable means "listed by ℕ", so the empty set is treated apart.)
ContinuumHypothesis : Set₁
ContinuumHypothesis =
  ∀ (S : SetOfReals 0ℓ) →
    ¬ NonEmpty S ⊎ Z.Countable (subsetoid S) ⊎ Equinumerous (subsetoid S) ℝ-setoid
```

Não a provamos nem a refutamos, e nem podemos: Gödel (1940) mostrou que ela é consistente com os
axiomas da teoria dos conjuntos, e Cohen (1963), que sua negação também é.

## Olhando para trás

As três construções seguem o mesmo padrão: representar os números que faltam por objetos que já
temos (pares, frações, conjuntos), definir a igualdade e verificar que tudo é compatível com ela.
Um assistente de provas não nos deixa pular nenhum passo. Em troca, ele nos mostrou coisas que as
apresentações informais escondem:

- onde a lógica clássica é realmente necessária (a ordem de ℝ, os supremos, os dígitos decimais);
- como o tamanho de uma proposição importa;
- como a escolha da representação afeta as provas (denominadores positivos, provas irrelevantes,
  diferenças de reais não negativos).

A formalização completa (seis capítulos, dos axiomas de Peano aos quatérnios) é verificada em
cerca de um minuto e meio, e o `flake.nix` na sua pasta reproduz a verificação com um único `nix flake check`.

O [próximo post](/pt/blog/2027/reais-como-sequencias-de-cauchy/) vai além do livro e constrói os
números reais mais uma vez, como sequências de Cauchy de racionais, desta vez sem lógica clássica.

## Referências

- J. Ferreira. _A Construção dos Números_. Textos Universitários, SBM.
- R. Dedekind. _Stetigkeit und irrationale Zahlen_. Vieweg, 1872.
- W. Rudin. _Principles of Mathematical Analysis_, Chapter 1 (appendix). McGraw-Hill, 1976.
- K. Gödel. _The Consistency of the Continuum Hypothesis_. Princeton University Press, 1940.
- P. Cohen. The independence of the continuum hypothesis. _PNAS_ 50(6), 1963.
