# Quatro cores: certificado integral (Conjectura 1)
Referência: A. El Zein e M. Mortada, Impact of local girth on the S-packing coloring of k-saturated subcubic graphs, §5, Conjectura 1, https://arxiv.org/html/2603.25113v1#S5 . Não é o contraexemplo de Wagner (outro artigo e outro conjunto de cores).

## Afirmação
Para todo grafo simples finito com grau máximo três em que vértices de grau três são independentes e cada qual pertence a um triângulo ou a um quadrado, existe uma coloração com os tipos 1, 2, 3 e 4. Dois vértices distintos de cor i têm distância superior a i. Não há limite de tamanho nem hipótese de conexidade. Um grafo de seis vértices desta classe exige quatro cores. Não se usou um solver genérico ou tabela de grafos até um tamanho máximo.

## Reproduzir
Instale o Lean 4.12.0 (commit dc2533473114), versão oficial https://github.com/leanprover/lean4/releases/tag/v4.12.0 . Em um shell POSIX, extraia o ZIP e execute sh verify.sh com lean no PATH, ou LEAN=/caminho/para/lean sh verify.sh. Esse script usa uma nova pasta temporária, recompila cada módulo a partir do texto e verifica as dependências dos alvos. Nenhuma dependência externa de prova ou Mathlib, e nenhuma conexão de rede após a instalação. A coloração é uma prova de existência clássica, não uma API de coloração em produção. A prova é validada para a representação declarada no código. Em um grafo finito, distância maior do que i entre vértices distintos equivale à ausência de passeio com comprimento ≤i.

## Mapa para a prova
Graph / Structure / Quotient / Marks: passeios e coloração; remoção das tampas; identificação das fibras de gêmeos; grau máximo dois e separação das marcas.
Coordinates: uma cadeia simples de comprimento limitado por finitude e máxima entre as que passam por um vértice. Seus vértices são fechados por vizinhança; somente vizinhos de índice consecutivo ou os dois extremos podem estar ligados.
Certificate / Semantic / Cyclic / Tiles / MarkCycles: palavras válidas, transportadas para passeios, com rotação e marcas arbitrárias, inclusive o caso sem marcas. Há testes finitos no Lean para palavras de fronteira; a passagem a todos os comprimentos é feita por indução.
Caps: cores para os acessórios das tampas e todo eixo finito com ou sem marca, com zero, uma ou duas tampas. O caso de uma extremidade sem tampa usa extensão auxiliar e restrição.
Restore / Area / Glue: normalização literal de cada triângulo terminal, injeção dos pétalos, marca 1 nas fibras múltiplas; escolha consistente de uma coloração por componente, mesmo quando o grafo é desconexo.
LineFacts / PathArea / CycleArea: índices, aresta de fechamento, embutimentos das áreas locais em caminho com tampas ou ciclo.
Literal / Final: passagem para quatro cores Fin 4 e negação explícita de passeios proibidos; composição incondicional ElZeinMortada.conjecture_1 e corolário de nitidez ElZeinMortada.optimality.
Sharp: construção explícita de seis vértices a partir do pentágono e prova de que três cores não bastam.

## O que mudou
A versão antiga Quatro_Cores_Checkpoint_Lean_2.zip (SHA-256 266e44bc5a3d178c172a7384080dfc4a92c875b9fa1e962a401ab68481159e1f) cobria só parte da demonstração. Esta íntegra substitui sua limitação sem sobrescrever o arquivo anterior. O teorema não pressupõe a classificação em caminhos/ciclos nem uma palavra ou coloração dada. Não há prova em aberto usada como entrada para o alvo. Os axiomas relatados pelo kernel são apenas propext, Classical.choice e Quot.sound, todos padrões. O SHA-256 identifica arquivos; não substitui a prova. A validação não estabelece prioridade mundial, autoria nem aprovação editorial. Nada foi publicado por esta verificação.
