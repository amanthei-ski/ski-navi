const CACHE = 'ski-navi-v3';
const ASSETS = ['./', 'index.html', 'style.css', 'app.js', 'network.json', 'status.json', 'manifest.webmanifest', 'icon.svg'];

self.addEventListener('install', (event) => {
  event.waitUntil(
    caches.open(CACHE).then((cache) => cache.addAll(ASSETS)).then(() => self.skipWaiting()),
  );
});

self.addEventListener('activate', (event) => {
  event.waitUntil(
    caches.keys()
      .then((keys) => Promise.all(keys.filter((k) => k !== CACHE).map((k) => caches.delete(k))))
      .then(() => self.clients.claim()),
  );
});

// Keep the app offline-ready. Status is handled network-first below, with a cached fallback.
self.addEventListener('fetch', (event) => {
  if (event.request.method !== 'GET') return;
  const url = new URL(event.request.url);
  if (url.origin !== self.location.origin) return;

  if (url.pathname.endsWith('/status.json')) {
    event.respondWith((async () => {
      const cached = await caches.match(event.request, { ignoreSearch: true });
      try {
        const response = await fetch(event.request, { cache: 'no-store' });
        if (response && response.ok) {
          try {
            const cache = await caches.open(CACHE);
            await cache.put(event.request, response.clone());
          } catch {
            // Return fresh network data even if the offline cache cannot be updated.
          }
          return response;
        }
        return cached || response;
      } catch {
        if (cached) return cached;
        return new Response('Statusdaten sind offline nicht verfügbar.', {
          status: 503,
          headers: { 'Content-Type': 'text/plain; charset=utf-8' },
        });
      }
    })());
    return;
  }

  // Other assets stay cache-first for fast, offline use.
  event.respondWith(
    caches.match(event.request, { ignoreSearch: true }).then((hit) => {
      const network = fetch(event.request).then((response) => {
        if (response && response.ok) {
          const copy = response.clone();
          caches.open(CACHE).then((cache) => cache.put(event.request, copy));
        }
        return response;
      }).catch(() => hit || caches.match('index.html'));
      return hit || network;
    }),
  );
});
